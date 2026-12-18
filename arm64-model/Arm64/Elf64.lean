-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Semantics

namespace Arm64

def BASE_VADDR : UInt64 := 0x400000
def CODE_OFFSET : UInt64 := 128
def ENTRY_VADDR : UInt64 := BASE_VADDR + CODE_OFFSET

private def pushU16LE (bs : ByteArray) (v : UInt16) : ByteArray :=
  (bs.push v.toUInt8).push (v >>> 8).toUInt8

private def pushU32LE (bs : ByteArray) (v : UInt32) : ByteArray :=
  let bs := bs.push v.toUInt8
  let bs := bs.push (v >>> 8).toUInt8
  let bs := bs.push (v >>> 16).toUInt8
  bs.push (v >>> 24).toUInt8

private def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let bs := pushU32LE bs v.toUInt32
  pushU32LE bs (v >>> 32).toUInt32

/-- Builds a static AArch64 Linux ELF64 (`EM_AARCH64 = 183`) executable from 32-bit machine words. -/
def buildElf64 (codeWords : List UInt32) : ByteArray := Id.run do
  let fileSize : UInt64 := CODE_OFFSET + UInt64.ofNat (4 * codeWords.length)
  let eIdent : Array UInt8 := #[
    0x7f, 0x45, 0x4c, 0x46, -- "\x7fELF"
    2,                      -- EI_CLASS = ELFCLASS64
    1,                      -- EI_DATA = ELFDATA2LSB
    1,                      -- EI_VERSION = EV_CURRENT
    0,                      -- EI_OSABI = ELFOSABI_NONE (SYSV)
    0,                      -- EI_ABIVERSION
    0, 0, 0, 0, 0, 0, 0     -- padding
  ]
  let mut out : ByteArray := ⟨eIdent⟩
  -- Elf64_Ehdr (64 bytes)
  out := pushU16LE out 2          -- e_type = ET_EXEC
  out := pushU16LE out 183        -- e_machine = EM_AARCH64
  out := pushU32LE out 1          -- e_version = EV_CURRENT
  out := pushU64LE out ENTRY_VADDR
  out := pushU64LE out 64         -- e_phoff
  out := pushU64LE out 0          -- e_shoff
  out := pushU32LE out 0          -- e_flags
  out := pushU16LE out 64         -- e_ehsize
  out := pushU16LE out 56         -- e_phentsize
  out := pushU16LE out 1          -- e_phnum
  out := pushU16LE out 64         -- e_shentsize
  out := pushU16LE out 0          -- e_shnum
  out := pushU16LE out 0          -- e_shstrndx
  -- Elf64_Phdr (56 bytes): PT_LOAD (PF_R | PF_X = 5)
  out := pushU32LE out 1          -- p_type = PT_LOAD
  out := pushU32LE out 5          -- p_flags = PF_R | PF_X
  out := pushU64LE out 0          -- p_offset
  out := pushU64LE out BASE_VADDR -- p_vaddr
  out := pushU64LE out BASE_VADDR -- p_paddr
  out := pushU64LE out fileSize   -- p_filesz
  out := pushU64LE out fileSize   -- p_memsz
  out := pushU64LE out 0x1000     -- p_align
  -- 8 bytes padding to CODE_OFFSET = 128
  out := pushU64LE out 0
  -- .text machine words
  for w in codeWords do
    out := pushU32LE out w
  return out

end Arm64
