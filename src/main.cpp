// DX-FINAL-1: Dixell XR60CX -> XY485 -> ESP32 -> MQTT.
// DX01..DX06 setpoint control, readback acknowledgement, password-protected LAN OTA.
// Original BM bridge is not involved. Keep your existing secrets.h.
#include <Arduino.h>
#include <esp_system.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <WiFi.h>
#include <WiFiClientSecure.h>
#include <PubSubClient.h>
#include <ArduinoOTA.h>
#include <esp_ota_ops.h>
#include "secrets.h"

#define ADDR_START 1
#define ADDR_END 6
#define PIN_RX 16
#define PIN_TX 17
#define PIN_DE 4
#define MODBUS_TIMEOUT_MS 400
#define MODBUS_GAP_MS 30
#define POLL_SLOT_MS 170
// Address hypotheses from the original firmware; NOT a verified register map.
#define REG_PROBE1 0x0100
#define REG_PROBE2 0x0101
#define REG_PROBE3 0x0102
#define REG_PROBE4 0x0103
#define REG_SETPOINT 0x035F
#define REG_PRESENCE 0x0108
#define COIL_BASE 512
#define COIL_READ_COUNT 32
#define COIL_ONOFF 513
static constexpr char FW_VERSION[] = "DX-FINAL-1";
// OTA: trusted LAN or VPN only. Do not expose port 3232 to the internet.
// Save this password privately; keep it unchanged in subsequent firmware.
#ifndef DIXELL_OTA_PASSWORD
#define DIXELL_OTA_PASSWORD "d87790661732247da85f8683c0da114e"
#endif
static constexpr uint16_t OTA_PORT = 3232;
static constexpr uint8_t SCAN_ADDR = 3;
static constexpr bool MAP_VERIFIED = false;
static constexpr int16_t MIN_SP = -200, MAX_SP = 100;
// Every configured XR60CX address supports setpoint writes.
static bool allowed(uint8_t addr) {
  return addr >= ADDR_START && addr <= ADDR_END;
}
static uint32_t commandToken[ADDR_END + 1] = {}, tokenIssuedAt[ADDR_END + 1] = {};
static bool commandPending = false, commandProcessing = false;
static uint8_t pendingAddr = 0;
static int16_t pendingRaw = 0;
static uint32_t pendingToken = 0, pendingQueuedAt = 0;
static bool scanActive = false;
static uint16_t scanIndex = 0;

static const char* BRIDGE_TOPIC = "dixell/bridge/status";
WiFiClientSecure net;
PubSubClient mqtt(net);
HardwareSerial& rs485 = Serial2;
uint8_t currentAddr = ADDR_START;
uint32_t lastPollMs = 0, lastWifiAttempt = 0, lastMqttAttempt = 0;
bool wifiAttempted = false, mqttAttempted = false;
static bool otaStarted = false, otaUpdating = false;
static bool otaSupported = false;

static uint16_t modbusCrc(const uint8_t* buf, size_t len) {
  uint16_t crc = 0xFFFF;
  for (size_t i = 0; i < len; ++i) {
    crc ^= buf[i];
    for (uint8_t b = 0; b < 8; ++b)
      crc = (crc & 1) ? (crc >> 1) ^ 0xA001 : crc >> 1;
  }
  return crc;
}

// Return: >=0 validated payload length without CRC; -1 no valid response;
// -2 valid Modbus exception (device is reachable, requested data unavailable).
static int modbusRequest(uint8_t addr, uint8_t func, uint16_t reg,
                         uint16_t count, uint8_t* buf, size_t capacity) {
  const bool write = func == 0x06;
  const uint8_t dataBytes = write ? 0 : (func == 0x01 ? (count + 7) / 8 : count * 2);
  const size_t normalLength = write ? 8 : 5u + dataBytes;
  if (capacity < normalLength || capacity < 5) return -1;
  uint8_t req[8] = {addr, func, uint8_t(reg >> 8), uint8_t(reg),
                    uint8_t(count >> 8), uint8_t(count), 0, 0};
  const uint16_t crc = modbusCrc(req, 6);
  req[6] = uint8_t(crc); req[7] = uint8_t(crc >> 8);
  delay(MODBUS_GAP_MS); // > 3.5 character times at 9600 baud
  while (rs485.available()) rs485.read();
  digitalWrite(PIN_DE, HIGH);
  delayMicroseconds(50);
  rs485.write(req, sizeof(req));
  rs485.flush();
  digitalWrite(PIN_DE, LOW);
  delayMicroseconds(50);

  size_t n = 0, expected = 0;
  const uint32_t start = millis();
  while (millis() - start < MODBUS_TIMEOUT_MS) {
    while (rs485.available()) {
      const int v = rs485.read();
      if (v < 0) break;
      if (n >= capacity) return -1;
      buf[n++] = uint8_t(v);
      if (n == 1 && buf[0] != addr) return -1;
      if (n == 2) {
        if (buf[1] == (func | 0x80)) expected = 5;
        else if (buf[1] == func) expected = normalLength;
        else return -1;
      }
      if (!write && n == 3 && buf[1] == func && buf[2] != dataBytes) return -1;
      if (expected && n == expected) {
        const uint16_t got = uint16_t(buf[n-2]) | (uint16_t(buf[n-1]) << 8);
        if (modbusCrc(buf, n-2) != got) return -1;
        if (buf[1] == (func | 0x80)) {
          Serial.printf("[MODBUS] DX%02u exception %u (reg 0x%04X)\n", addr, buf[2], reg);
          return -2;
        }
        if (write && memcmp(buf, req, 6) != 0) return -1;
        return int(n-2);
      }
    }
    delay(1);
  }
  return -1;
}

static int readRegister(uint8_t addr, uint16_t reg, int16_t& result) {
  uint8_t buf[7];
  const int r = modbusRequest(addr, 0x03, reg, 1, buf, sizeof(buf));
  mqtt.loop();
  if (r == 5) { result = int16_t((uint16_t(buf[3]) << 8) | buf[4]); return 1; }
  return r == -2 ? -2 : -1;
}
static int readCoils(uint8_t addr, uint32_t& result) {
  uint8_t buf[9];
  const int r = modbusRequest(addr, 0x01, COIL_BASE, COIL_READ_COUNT, buf, sizeof(buf));
  mqtt.loop();
  if (r != 7) return r == -2 ? -2 : -1;
  result = 0;
  for (uint8_t i = 0; i < 4; ++i) result |= uint32_t(buf[3+i]) << (8*i);
  return 1;
}
static String topicFor(uint8_t addr, const char* suffix) {
  char topic[40];
  snprintf(topic, sizeof(topic), "dixell/DX%02u/%s", addr, suffix);
  return String(topic);
}
static bool publishStatus(uint8_t addr, bool online) {
  char body[64];
  snprintf(body, sizeof(body), "{\"device\":\"DX%02u\",\"online\":%s}", addr, online ? "true" : "false");
  return mqtt.publish(topicFor(addr, "status").c_str(), body, false);
}
static void formatValue(char* out, bool valid, int16_t value) {
  if (valid) snprintf(out, 12, "%d", int(value));
  else strcpy(out, "null");
}

// Serial 's': take a read-only snapshot, four extra registers per round.
// Each line includes the exact zero-based Modbus address and signed raw value.
static void scanStep(uint8_t addr, bool coilsOk, uint32_t coils) {
  if (!scanActive || addr != SCAN_ADDR || !mqtt.connected()) return;
  if (scanIndex == 0) {
    Serial.println("[SCAN] BEGIN DX03 (0100..010F, 0300..035F)");
    if (coilsOk) Serial.printf("[SCAN] coils 512..543 = 0x%08lX\n", (unsigned long)coils);
    else Serial.println("[SCAN] coils unavailable");
  }
  for (int j = 0; j < 4 && scanIndex < 112; ++j, ++scanIndex) {
    uint16_t reg = scanIndex < 16 ? 0x0100 + scanIndex : 0x0300 + scanIndex - 16;
    int16_t v = 0;
    const int result = readRegister(addr, reg, v);
    if (result == 1) Serial.printf("[SCAN] 0x%04X = %d\n", reg, int(v));
    else Serial.printf("[SCAN] 0x%04X = %s\n", reg, result == -2 ? "exception" : "no response");
  }
  if (scanIndex >= 112) { scanActive = false; Serial.println("[SCAN] END DX03"); }
}

static void publishState(uint8_t addr) {
  uint32_t coils = 0;
  const int coilResult = readCoils(addr, coils);
  const bool coilsOk = coilResult == 1;
  if (!mqtt.connected()) return;
  // Fast offline path: only two requests for a nonresponding controller.
  if (coilResult == -1) {
    int16_t ignored = 0;
    if (readRegister(addr, REG_PRESENCE, ignored) == -1) {
      Serial.printf("[MODBUS] DX%02u: OFFLINE\n", addr);
      commandToken[addr] = 0;
      publishStatus(addr, false);
      return;
    }
  }
  const uint16_t registers[] = {REG_PROBE1, REG_PROBE2, REG_PROBE3, REG_PROBE4, REG_SETPOINT};
  int16_t vals[5] = {};
  bool ok[5] = {};
  for (size_t i = 0; i < 5; ++i) {
    ok[i] = readRegister(addr, registers[i], vals[i]) == 1 && vals[i] != INT16_MAX;
    if (!mqtt.connected()) return;
  }
  // Re-evaluate reachability after polling: do not send ONLINE from an old probe
  // if subsequent reads all failed and coils were not available.
  if (!coilsOk && !ok[0] && !ok[1] && !ok[2] && !ok[3] && !ok[4]) {
    // A valid exception still proves Modbus communication, not sensor data.
    int16_t ignored = 0;
    if (readRegister(addr, REG_PRESENCE, ignored) == -1) {
      commandToken[addr] = 0;
      publishStatus(addr, false);
      return;
    }
  }
  uint16_t alm = 0;
  if (coilsOk) {
    if (coils & (1UL << (525-COIL_BASE))) alm |= 1 << 0;
    if (coils & (1UL << (526-COIL_BASE))) alm |= 1 << 1;
    for (int c = 521; c <= 524; ++c) if (coils & (1UL << (c-COIL_BASE))) alm |= 1 << 2;
    if (coils & (1UL << (529-COIL_BASE))) alm |= 1 << 3;
    if (coils & (1UL << (532-COIL_BASE))) alm |= 1 << 4;
    if (coils & (1UL << (538-COIL_BASE))) alm |= 1 << 15;
    if (MAP_VERIFIED) {
      for (int i = 0; i < 4; ++i) if (coils & (1UL << (521+i-COIL_BASE))) ok[i] = false;
    }
  }
  char text[5][12], alarmText[12], coilText[12];
  for (size_t i = 0; i < 5; ++i) formatValue(text[i], ok[i], vals[i]);
  if (coilsOk) {
    snprintf(alarmText, sizeof(alarmText), "%u", unsigned(alm));
    snprintf(coilText, sizeof(coilText), "%lu", (unsigned long)coils);
  } else { strcpy(alarmText, "null"); strcpy(coilText, "null"); }
  const char* on = !coilsOk ? "null" : (coils & (1UL << (COIL_ONOFF-COIL_BASE))) ? "true" : "false";
  const bool control = allowed(addr) && ok[4];
  if (!control) commandToken[addr] = 0;
  else if (!(commandPending && pendingAddr == addr) &&
           (!commandToken[addr] || millis() - tokenIssuedAt[addr] > 25000)) {
    do { commandToken[addr] = esp_random(); } while (!commandToken[addr]);
    tokenIssuedAt[addr] = millis();
  }
  char payload[640];
  snprintf(payload, sizeof(payload),
    "{\"device\":\"DX%02u\",\"type\":\"dixell\",\"t1\":%s,\"t2\":%s,\"t3\":%s,\"t4\":%s,"
    "\"sp\":%s,\"on\":%s,\"alm\":%s,\"coils\":%s,\"map_verified\":%s,\"bench_mode\":false,\"fw\":\"%s\",\"setpoint_control\":%s,\"command_token\":%lu,\"uptime_ms\":%lu,\"rssi\":%d}",
    addr, text[0], text[1], text[2], text[3], text[4], on, alarmText, coilText,
    MAP_VERIFIED ? "true" : "false", FW_VERSION, control ? "true" : "false", control ? (unsigned long)commandToken[addr] : 0UL, (unsigned long)millis(), WiFi.RSSI());
  const bool sent = mqtt.publish(topicFor(addr, "state").c_str(), payload, false);
  if (sent) publishStatus(addr, true);
  Serial.printf("[MODBUS] DX%02u: ONLINE coils=%s P1=%s P2=%s SP=%s MQTT=%s control=%s\n", addr,
                coilsOk ? "OK" : "N/A", text[0], text[1], text[4], sent ? "OK" : "FAIL", control ? "YES" : "NO");
  if (addr == SCAN_ADDR && scanActive) {
    Serial.printf("[DX%02u RAW] P1=%s P2=%s P3=%s P4=%s SP=%s ", addr, text[0], text[1], text[2], text[3], text[4]);
    if (coilsOk) Serial.printf("coils=0x%08lX\n", (unsigned long)coils);
    else Serial.println("coils=N/A");
  }
  scanStep(addr, coilsOk, coils);
}

static void publishAck(uint8_t addr, uint32_t token, bool ok, const char* reason, bool hasActual = false, int16_t actual = 0) {
  char body[192], value[12];
  formatValue(value, hasActual, actual);
  snprintf(body, sizeof(body), "{\"device\":\"DX%02u\",\"action\":\"setpoint\",\"token\":%lu,\"ok\":%s,\"reason\":\"%s\",\"raw\":%s}",
    addr, (unsigned long)token, ok ? "true" : "false", reason, value);
  mqtt.publish(topicFor(addr, "ack").c_str(), body, false);
  Serial.printf("[SETPOINT] DX%02u %s raw=%s token=%lu\n", addr, reason, value, (unsigned long)token);
}

// No Modbus I/O inside MQTT callback: queue one validated command.
// Exact wire format emitted by the Flutter client; no retained write is accepted
// without the current short-lived, single-use token from a fresh state.
static void onMqttMessage(char* topic, byte* payload, unsigned int length) {
  uint8_t addr = 0;
  for (uint8_t a = ADDR_START; a <= ADDR_END; ++a) {
    if (topicFor(a, "cmd") == topic) { addr = a; break; }
  }
  if (otaUpdating || !allowed(addr) || length >= 100) return;
  if (memchr(payload, 0, length)) return;
  char body[100]; memcpy(body, payload, length); body[length] = 0;
  const char* prefix = "{\"action\":\"setpoint\",\"raw\":";
  if (strncmp(body, prefix, strlen(prefix)) != 0) return;
  char* end = nullptr;
  errno = 0;
  const long raw = strtol(body + strlen(prefix), &end, 10);
  const char* mid = ",\"token\":";
  if (errno == ERANGE || end == body + strlen(prefix) || strncmp(end, mid, strlen(mid)) != 0) return;
  const char* tokenStart = end + strlen(mid);
  if (*tokenStart < '0' || *tokenStart > '9') return;
  errno = 0;
  const unsigned long token = strtoul(tokenStart, &end, 10);
  if (errno == ERANGE || strcmp(end, "}") != 0 || token == 0) return;
  if ((commandPending || commandProcessing) && addr == pendingAddr && token == pendingToken) return;
  if (token != commandToken[addr] || millis() - tokenIssuedAt[addr] > 25000) return;
  if (commandPending || commandProcessing) { publishAck(addr, token, false, "busy"); commandToken[addr] = 0; return; }
  if (raw < MIN_SP || raw > MAX_SP) { publishAck(addr, token, false, "out_of_range"); commandToken[addr] = 0; return; }
  commandToken[addr] = 0; // consume before any write
  pendingAddr = addr;
  pendingRaw = (int16_t)raw; pendingToken = (uint32_t)token; pendingQueuedAt = millis(); commandPending = true;
}

static void processCommand() {
  if (!commandPending) return;
  commandPending = false;
  commandProcessing = true;
  struct ProcessingGuard { ~ProcessingGuard() { commandProcessing = false; } } guard;
  const uint8_t addr = pendingAddr;
  const uint32_t token = pendingToken;
  const int16_t raw = pendingRaw;
  if (!mqtt.connected()) return;
  if (millis() - pendingQueuedAt > 10000) { publishAck(addr, token, false, "expired_queue"); return; }
  int16_t before = 0, actual = 0;
  if (readRegister(addr, REG_SETPOINT, before) != 1) {
    publishAck(addr, token, false, "no_read_before_write"); return;
  }
  if (!mqtt.connected()) return;
  if (before == raw) {
    publishAck(addr, token, true, "verified", true, before);
    publishState(addr);
    return;
  }
  uint8_t buf[8];
  const int result = modbusRequest(addr, 0x06, REG_SETPOINT, uint16_t(raw), buf, sizeof(buf));
  const bool readOk = readRegister(addr, REG_SETPOINT, actual) == 1;
  const bool ok = result == 6 && readOk && actual == raw;
  publishAck(addr, token, ok, ok ? "verified" : (result != 6 ? "write_not_confirmed" : "readback_mismatch"), readOk, actual);
  // Refresh addressed device state immediately; normal round-robin resumes afterwards.
  publishState(addr);
}

static bool ensureNetwork() {
  if (WiFi.status() != WL_CONNECTED) {
    if (mqtt.connected()) net.stop(); // abrupt loss: broker LWT can take effect
    if (!wifiAttempted || millis() - lastWifiAttempt >= 15000) {
      wifiAttempted = true; lastWifiAttempt = millis();
      Serial.println("[WIFI] connecting"); WiFi.begin(WIFI_SSID, WIFI_PASSWORD);
    }
    return false;
  }
  if (mqtt.connected()) return mqtt.loop();
  if (mqttAttempted && millis() - lastMqttAttempt < 5000) return false;
  mqttAttempted = true; lastMqttAttempt = millis();
  String clientId = "dixell_bridge_" + String((uint32_t)ESP.getEfuseMac(), HEX);
  if (!mqtt.connect(clientId.c_str(), MQTT_USER, MQTT_PASSWORD, BRIDGE_TOPIC, 1, true, "{\"online\":false}")) {
    Serial.printf("[MQTT] connect failed: %d\n", mqtt.state()); return false;
  }
  if (!mqtt.publish(BRIDGE_TOPIC, "{\"online\":true}", true)) { net.stop(); return false; }
  memset(commandToken, 0, sizeof(commandToken));
  memset(tokenIssuedAt, 0, sizeof(tokenIssuedAt));
  commandPending = false;
  if (!mqtt.subscribe("dixell/+/cmd")) { net.stop(); return false; }
  Serial.println("[MQTT] connected");
  currentAddr = ADDR_START;
  return true;
}

// ArduinoOTA is provided by the ESP32 Arduino core. It is not a cloud OTA service.
static void setupOta() {
  otaSupported = esp_ota_get_next_update_partition(nullptr) != nullptr;
  if (!otaSupported) {
    Serial.println("[OTA] unavailable: no OTA app partition; USB still works");
    return;
  }
  ArduinoOTA.setHostname("dixell-bridge");
  ArduinoOTA.setPort(OTA_PORT);
  ArduinoOTA.setPassword(DIXELL_OTA_PASSWORD);
  ArduinoOTA.onStart([]() {
    otaUpdating = true;
    commandPending = false;
    memset(commandToken, 0, sizeof(commandToken));
    memset(tokenIssuedAt, 0, sizeof(tokenIssuedAt));
    scanActive = false;
    // Pause remote writes and publish OFFLINE before flashing.
    if (mqtt.connected()) {
      for (uint8_t a = ADDR_START; a <= ADDR_END; ++a) publishStatus(a, false);
      mqtt.publish(BRIDGE_TOPIC, "{\"online\":false}", true);
      mqtt.disconnect();
    }
    digitalWrite(PIN_DE, LOW);
    Serial.println("[OTA] update started; Modbus polling paused");
  });
  ArduinoOTA.onEnd([]() {
    Serial.println("[OTA] update finished; rebooting");
  });
  ArduinoOTA.onError([](ota_error_t error) {
    Serial.printf("[OTA] error %u\n", unsigned(error));
    if (otaUpdating) {
      otaUpdating = false;
      mqttAttempted = false;
      currentAddr = ADDR_START;
    }
  });
}

static void serviceOta() {
  if (!otaSupported) return;
  if (WiFi.status() != WL_CONNECTED) {
    if (otaStarted) { ArduinoOTA.end(); otaStarted = false; }
    return;
  }
  if (!otaStarted) {
    ArduinoOTA.begin();
    otaStarted = true;
    Serial.print("[OTA] LAN IP: ");
    Serial.println(WiFi.localIP());
    Serial.println("[OTA] port 3232; password in DIXELL_OTA_PASSWORD");
  }
  ArduinoOTA.handle();
}

void setup() {
  Serial.begin(115200);
  pinMode(PIN_DE, OUTPUT); digitalWrite(PIN_DE, LOW);
  rs485.begin(9600, SERIAL_8N1, PIN_RX, PIN_TX);
  WiFi.mode(WIFI_STA);
  net.setInsecure(); // Original compatibility mode; replace with CA verification later.
  mqtt.setServer(MQTT_HOST, MQTT_PORT);
  mqtt.setKeepAlive(15);
  mqtt.setSocketTimeout(5);
  mqtt.setBufferSize(2048);
  mqtt.setCallback(onMqttMessage);
  setupOta();
  Serial.println("=== DX-FINAL-1 | DX01-DX06 | setpoint -20..+10 C ===");
  Serial.println("[SCAN] s = read-only scan DX03");
}
void loop() {
  serviceOta();
  if (otaUpdating) { delay(10); return; }
  while (Serial.available()) {
    const int c = Serial.read();
    if ((c == 's' || c == 'S') && !scanActive) { scanIndex = 0; scanActive = true; Serial.println("[SCAN] queued"); }
  }
  if (!ensureNetwork()) { delay(10); return; }
  processCommand();
  if (millis() - lastPollMs >= POLL_SLOT_MS) {
    lastPollMs = millis();
    publishState(currentAddr);
    if (++currentAddr > ADDR_END) currentAddr = ADDR_START;
  }
  delay(1);
}
