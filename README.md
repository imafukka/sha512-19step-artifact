# Verification data for 19-step SHA-512

Companion files for *Padded Preimages for 19-Step SHA-512 and Carry Languages of Sparse Word Maps* by Vladimir Melnikov and Stanislav Lezhen.

## Check the six messages

Run from the root of this repository with Python 3 and its standard library.

```sh
python3 verify_witnesses.py
```

The checker compares the full-round reference implementation against Python's hashlib on the message `abc`. It then checks the padding, the standard initial value and all 512 output bits of each of the six 111-byte messages under 19 steps. The same script checks twelve additional reduced-round collision examples. A successful run reports 18 verified witnesses.

## Check the Lean proofs and the six appendix blocks

From the same directory run the following command with the toolchain selected by `lean-toolchain`.

```sh
python3 audit_carries.py
```

The script compiles both modules and runs `#print axioms` on their public theorems. `CarryDuality.lean` proves that two solutions for one target with the same low byte coincide, and that a duplicate-free list of solutions has length at most 256. `CheckMessages.lean` checks the padding and all eight digest words for each printed block by kernel reduction. The four named targets are supplied as literal digest words. The Python check independently obtains them from hashlib.

The average-image bounds and the real-valued spectral calculation have paper proofs. The package checks the reported solutions. It does not contain the search implementation or timing logs.

Correspondence: imafukka@proton.me
