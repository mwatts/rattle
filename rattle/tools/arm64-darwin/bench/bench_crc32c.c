/* Copyright 2026 Anthropic PBC
 * SPDX-License-Identifier: Apache-2.0
 *
 * Matching C reference for `examples/bench_crc32c_darwin.rt`:
 * Hashes a 256-byte buffer 65,536 times (16 MiB = 16,777,216 bytes) using the
 * exact same pure bit-by-bit Castagnoli CRC32C algorithm.
 */

#include <stddef.h>
#include <stdint.h>

static const uint32_t CRC32C_POLY = 0x82F63B78u;

static uint32_t crc32c_step_bit(uint32_t c) {
    if ((c & 1u) != 0u) {
        return (c >> 1) ^ CRC32C_POLY;
    }
    return c >> 1;
}

static uint32_t crc32c_byte(uint32_t crc, uint8_t byte) {
    uint32_t c = crc ^ (uint32_t)byte;
    for (uint32_t bit = 0; bit < 8; bit++) {
        c = crc32c_step_bit(c);
    }
    return c;
}

__attribute__((noinline))
static uint32_t crc32c(const uint8_t *data, size_t len) {
    uint32_t acc = 0xFFFFFFFFu;
#ifdef USE_HW_CRC32C
    for (size_t i = 0; i < len; i++) {
        acc = __builtin_arm_crc32cb(acc, data[i]);
    }
#else
    for (size_t i = 0; i < len; i++) {
        acc = crc32c_byte(acc, data[i]);
    }
#endif
    return acc ^ 0xFFFFFFFFu;
}

int main(void) {
    uint8_t buf[256];
    for (size_t i = 0; i < 256; i++) {
        buf[i] = (uint8_t)(i & 0xFFu);
    }

    uint32_t sink = 0;
    for (uint32_t iter = 0; iter < 65536u; iter++) {
        sink ^= crc32c(buf, sizeof(buf));
    }

    return sink == 0u ? 0 : 1;
}
