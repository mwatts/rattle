-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Semantics

namespace Arm64.BareMetal

/-- QEMU `virt` PL011 UART0 data register MMIO address. -/
def UART0_DR : UInt64 := 0x09000000

/-- Greeting printed over PL011 UART before PSCI shutdown. -/
def uartMessage : String :=
  "Hello from verified Arm64 encoder on QEMU!\n"

/-- Emits `[movz X1 #byte; str32 X1 X0 0]` for every UTF-8 byte in `msg`. -/
def emitUartBytes (msg : String) : List Instr :=
  msg.toUTF8.toList.flatMap fun b =>
    [ .movz X1 (BitVec.ofNat 16 b.toNat) 0#2,
      .str32 X1 X0 0#12 ]

/-- Bare-metal AArch64 program writing `uartMessage` to QEMU PL011 UART0 and powering off via PSCI `SYSTEM_OFF` (`0x84000008`). -/
def helloUartInstrs : List Instr :=
  [ .movz X0 0x0000#16 0#2,
    .movk X0 0x0900#16 1#2 ] ++
  emitUartBytes uartMessage ++
  [ .movz X0 0x0008#16 0#2,
    .movk X0 0x8400#16 1#2,
    .hvc 0#16 ]

/-- Encoded 32-bit machine words via verified `Arm64.encode`. -/
def helloUartWords : List UInt32 :=
  helloUartInstrs.map encode

/-- Flat little-endian binary image bootable directly with `qemu-system-aarch64 -M virt -bios none -kernel`. -/
def helloUartFlatBin : ByteArray :=
  (helloUartInstrs.flatMap fun i => u32ToBytesLE (encode i)).foldl ByteArray.push ByteArray.empty

/-- Every emitted bare-metal instruction satisfies the verified ISA round-trip property. -/
theorem helloUartInstrs_decode_encode :
    ∀ i ∈ helloUartInstrs, decode (encode i) = some i :=
  fun i _ => decode_encode i

end Arm64.BareMetal
