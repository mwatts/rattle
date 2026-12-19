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

/-- Computes `fib(10) = 55` in ARM64 registers, converts the result to ASCII decimal via
repeated subtraction, prints `"fib(10)=55\n"` to QEMU PL011 UART0, and powers off via PSCI. -/
def fibUartInstrs : List Instr :=
  -- Compute fib(10) into X2: a=X2(0), b=X3(1), i=X4(0), lim=X5(10), tmp=X6
  [ .movz X2 0#16 0#2,
    .movz X3 1#16 0#2,
    .movz X4 0#16 0#2,
    .movz X5 10#16 0#2,
    -- loop [4]: if i >= lim, jump to [11]
    .cmpReg X4 X5,
    .bCond Cond.CS 6#19,
    .addReg X6 X2 X3,
    .orrReg X2 XZR X3,
    .orrReg X3 XZR X6,
    .addImm X4 X4 1#12 0#1,
    .b (BitVec.ofInt 26 (-6)),
    -- [11]: Load PL011 UART0 base address 0x09000000 into X0
    .movz X0 0x0000#16 0#2,
    .movk X0 0x0900#16 1#2 ] ++
  emitUartBytes "fib(10)=" ++
  -- Convert X2 (0..99) to 2 decimal ASCII digits via repeated subtraction of 10
  [ .movz X7 0#16 0#2,            -- tens = 0
    .movz X8 10#16 0#2,           -- divisor = 10
    .cmpReg X2 X8,                -- if rem < 10, exit loop
    .bCond Cond.CC 4#19,          -- skip sub/inc/b
    .subReg X2 X2 X8,
    .addImm X7 X7 1#12 0#1,
    .b (BitVec.ofInt 26 (-4)),
    .addImm X7 X7 48#12 0#1,      -- '0' + tens
    .str32 X7 X0 0#12,
    .addImm X2 X2 48#12 0#1,      -- '0' + ones
    .str32 X2 X0 0#12,
    .movz X1 10#16 0#2,           -- '\n'
    .str32 X1 X0 0#12,
    -- PSCI SYSTEM_OFF (0x84000008)
    .movz X0 0x0008#16 0#2,
    .movk X0 0x8400#16 1#2,
    .hvc 0#16 ]

/-- Flat little-endian binary image computing and printing `fib(10)=55\n` on QEMU `virt`. -/
def fibUartFlatBin : ByteArray :=
  (fibUartInstrs.flatMap fun i => u32ToBytesLE (encode i)).foldl ByteArray.push ByteArray.empty

/-- Every emitted bare-metal Fibonacci instruction satisfies `decode (encode i) = some i`. -/
theorem fibUartInstrs_decode_encode :
    ∀ i ∈ fibUartInstrs, decode (encode i) = some i :=
  fun i _ => decode_encode i

#print axioms fibUartInstrs_decode_encode

end Arm64.BareMetal
