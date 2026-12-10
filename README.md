# Verification data for 19-step SHA-512

Companion files for *Padded Preimages for 19-Step SHA-512 and Carry Languages of Sparse Word Maps* by Vladimir Melnikov and Stanislav Lezhen.

## Check the six messages

Run from the root of this repository with Python 3 and its standard library.

```sh
python3 verify_witnesses.py
```

The checker compares the full-round reference implementation against Python's hashlib on the message `abc`. It then checks the padding, the standard initial value and all 512 output bits of each of the six 111-byte messages under 19 steps. The same script checks twelve additional reduced-round collision examples. A successful run reports 18 verified witnesses.

## Check the word identities

With the version of Lean selected by `lean-toolchain`, run

```sh
lean CarryDuality.lean
```

The module contains proofs about carry patterns, linear constraints and the 64-bit word map in the paper. These files check the supplied messages and word identities. The search implementation and historical timing logs are outside this verification package.

Correspondence: imafukka@proton.me
