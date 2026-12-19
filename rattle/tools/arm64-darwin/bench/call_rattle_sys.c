// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// Native Apple Silicon C harness to invoke the real compiled `rattle-sys`
// `crc32c` symbol if lowered directly from `rattle-sys` `.rtb`.

#include <stdint.h>
#include <stdio.h>

extern uint32_t rattle_sys_crc32c(const uint8_t *ptr, uint64_t len);

int main(void) {
    const uint8_t msg[] = "123456789";
    uint32_t got = rattle_sys_crc32c(msg, 9);
    if (got == 0xe3069283u) {
        printf("call_rattle_sys: crc32c=0x%08x OK\n", got);
        return 0;
    }
    fprintf(stderr, "call_rattle_sys: expected 0xe3069283, got 0x%08x\n", got);
    return 1;
}
