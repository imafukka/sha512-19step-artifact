import Std

/- Check the six single-block examples in the appendix. Lists are in big-endian
   word order. K contains just the first 19 standard round constants. -/
namespace Sha512Examples
abbrev Word := BitVec 64

structure State where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word

def State.words (s : State) := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

def step (s : State) (k w : Word) : State :=
  let s1 := s.e.rotateRight 14 ^^^ s.e.rotateRight 18 ^^^ s.e.rotateRight 41
  let choice := (s.e &&& s.f) ^^^ (~~~s.e &&& s.g)
  let t1 := s.h + s1 + choice + k + w
  let s0 := s.a.rotateRight 28 ^^^ s.a.rotateRight 34 ^^^ s.a.rotateRight 39
  let majority := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  ⟨t1 + (s0 + majority), s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def expand (w : Array Word) (t : Nat) : Array Word :=
  let x := w[t-15]!
  let y := w[t-2]!
  let s0 := x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)
  let s1 := y.rotateRight 19 ^^^ y.rotateRight 61 ^^^ (y >>> 6)
  w.push (w[t-16]! + s0 + w[t-7]! + s1)

def iv : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

def constants : List Word :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
   0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
   0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
   0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5]

def digest19 (block : Array Word) : List Word :=
  let schedule := [16, 17, 18].foldl expand block
  let result := (constants.zip schedule.toList).foldl (fun s kw => step s kw.1 kw.2) iv
  List.zipWith (· + ·) iv.words result.words

def padded111 (block : Array Word) : Bool :=
  block.size == 16 && (block[13]! &&& 0xff) == 0x80 &&
  block[14]! == 0 && block[15]! == 888

def zeroBlock : Array Word :=
  #[0x94b6f8f278f01f32, 0x46874fed2beef154, 0x44cc15297f1e15d3, 0x7edcbb8a05a076f7,
   0x89d7b644ca8aa014, 0x080d20b51d417869, 0x24103a5a27e5b09d, 0xd49f23210262fec6,
   0xe9a972896bf4bfc9, 0x9841e2ba302fb625, 0x147cacefe35a8737, 0x26af45de4abbfaf9,
   0x14bc26663a67e590, 0xee08eaac5a886680, 0x0000000000000000, 0x0000000000000378]

theorem zero_valid : padded111 zeroBlock = true ∧
    digest19 zeroBlock =
  [0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000] := by decide +kernel

def onesBlock : Array Word :=
  #[0xc6ccd776e20fcd1c, 0x446522ca18ecf30c, 0x7f3e63703af617dc, 0x9cbfc4c71a5cb9f2,
   0xd279567b26612057, 0x7d5d4bfdbf507a77, 0x63ad3b3b5f82f28d, 0xb2463e309f95a287,
   0x14e56e69461eac2a, 0xc3f3d7c1705f7c8b, 0xd5338530eeb6a069, 0x9c1566594a4f09fe,
   0x28c5f986553e6fce, 0x5a4e16b358982680, 0x0000000000000000, 0x0000000000000378]

theorem ones_valid : padded111 onesBlock = true ∧
    digest19 onesBlock =
  [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
   0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff] := by decide +kernel

def emptyBlock : Array Word :=
  #[0xc18f211ee778cf46, 0x4d809e164cf4a067, 0x87cc7fbedb84cbe0, 0x5503ead0287b1292,
   0x5cb7b1d6d6fe249b, 0xa80f06f3eb4faccf, 0x71b4580dddf7c8b8, 0x6e97e7ef0f0d23bf,
   0x271b1fa54ea72fae, 0x7222de8be5fc3450, 0xf68c80e191472561, 0x9e860de108dd5da5,
   0x7d31235436f4557a, 0x54b31685dbefa280, 0x0000000000000000, 0x0000000000000378]

theorem empty_valid : padded111 emptyBlock = true ∧
    digest19 emptyBlock =
  [0xcf83e1357eefb8bd, 0xf1542850d66d8007, 0xd620e4050b5715dc, 0x83f4a921d36ce9ce,
   0x47d0d13c5d85f2b0, 0xff8318d2877eec2f, 0x63b931bd47417a81, 0xa538327af927da3e] := by decide +kernel

def abcBlock : Array Word :=
  #[0x6963a1e520f66263, 0x38d020715abdd6da, 0xf40b05c495cc96b4, 0xb0c321231131297d,
   0x82f303b244623f79, 0xcdc3e8b4dcbbf748, 0x16eca97fca9b64a0, 0x9aa7266a202d9f66,
   0x6d6e1839d57b15e7, 0x5e1671807eecaf05, 0x271b691551b63065, 0x06a386f3748ea6bb,
   0x903b31fa9fc79769, 0x3fdc20f1d290cf80, 0x0000000000000000, 0x0000000000000378]

theorem abc_valid : padded111 abcBlock = true ∧
    digest19 abcBlock =
  [0xddaf35a193617aba, 0xcc417349ae204131, 0x12e6fa4e89a97ea2, 0x0a9eeee64b55d39a,
   0x2192992a274fc1a8, 0x36ba3c23a3feebbd, 0x454d4423643ce80e, 0x2a9ac94fa54ca49f] := by decide +kernel

def helloBlock : Array Word :=
  #[0x9b46e8a90b7398ba, 0x04e357fba4e0f3a6, 0xd69bd929cda7a449, 0x14b9563c13d8f5bc,
   0x864a327c6c01a029, 0xcb1c90a489a80c33, 0xa227fd2ed3a487f4, 0x25e5df0f9bb14f35,
   0xc488f4298a874bb1, 0x0daafb3cbcbcb86e, 0xa0b18a9c4e14df32, 0xb4a737595b392bba,
   0xb7f247f97fa87cfa, 0x01fc17e4ab8ba080, 0x0000000000000000, 0x0000000000000378]

theorem hello_valid : padded111 helloBlock = true ∧
    digest19 helloBlock =
  [0x9b71d224bd62f378, 0x5d96d46ad3ea3d73, 0x319bfbc2890caada, 0xe2dff72519673ca7,
   0x2323c3d99ba5c11d, 0x7c7acc6e14b8c5da, 0x0c4663475c2e5c3a, 0xdef46f73bcdec043] := by decide +kernel

def swanBlock : Array Word :=
  #[0x252dacfd91b84759, 0xc63ed5a88ae054ae, 0xc946ae140e97d43d, 0x0b699f2571854347,
   0x71c5b9f84d2d5264, 0x8b8806906be756b1, 0x613943f2026cd7e3, 0x8a8bec29985cbaf8,
   0x493459267afe8902, 0x1da5b8f9b081242b, 0x51b035b9450e25cb, 0xf3a8967241fcc00b,
   0x668a61659248b4df, 0xd26997d786277f80, 0x0000000000000000, 0x0000000000000378]

theorem swan_valid : padded111 swanBlock = true ∧
    digest19 swanBlock =
  [0x50bd1afea602ea46, 0x9ba22361c59498cb, 0x0270821fb1b462d9, 0x89c9f63bbc37d2e0,
   0xe8fdbb131b57059d, 0xa0ccdf56850cc0ff, 0x831b33712a8c6542, 0x12b9b446d0a2d86f] := by decide +kernel

end Sha512Examples
