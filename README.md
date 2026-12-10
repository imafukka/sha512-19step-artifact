# Verification data for 19-step SHA-512

Companion files for *Padded Preimages for 19-Step SHA-512 and Carry Languages of Sparse Word Maps* by Vladimir Melnikov and Stanislav Lezhen.

## Check the six messages

Run from the root of this repository with Python 3 and its standard library.

```sh
python3 verify_witnesses.py
```

The checker compares the full-round reference implementation against Python's hashlib on the message `abc`. It then checks the padding, the standard initial value and all 512 output bits of each of the six 111-byte messages under 19 steps. The same script checks twelve additional reduced-round collision examples. A successful run reports 18 verified witnesses.

## Check the Lean proofs and the six appendix blocks

The project pins Lean 4.36.0 and Mathlib v4.36.0. From the repository root, fetch the dependency and its compiled cache, then run the audit.

```sh
lake update
lake exe cache get
python3 audit_carries.py
```

With a prebuilt Mathlib checkout at the pinned revision, run `python3 audit_carries.py --mathlib /path/to/mathlib4`. The audit builds the paper modules in a temporary directory, prints `#print axioms` for every public theorem, and rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.

| Theorem 5 | Lean declaration | What is checked |
| --- | --- | --- |
| 1 | `FiberImage.planted_kernel`, `FiberImage.kernel_dimension` | Exact translate of an XOR-closed direction space containing zero, with cardinality (2^d) and the stated dimension bound. |
| 2 | `FiberImage.uniform_difference`, `FiberImage.independent_bits` | Uniformity for every fixed input and the joint law of any list of distinct bit positions. |
| 3 | `TheoremFive.deficit_mean` | Mean over all words, with the correction for low output rows having two taps. `Layer.active_count` and `Layer.free_count` identify the counted rows and free positions. |
| 4 | `TheoremFive.average_image`, `TheoremFive.exponential_decay` | The average fraction of outputs reached by the modular difference, including the displayed constants and exponential decay. |

These declarations are in the `SHA256.Swan` namespace. In `TheoremFive.lean` the width is `n+1`. The row masks specify the bits used in each output parity. The concentration proof in `CubeTail.lean` averages over one Boolean coordinate at a time and uses Mathlib’s bound on the hyperbolic cosine.

`CarryDuality.lean` also proves that solutions for one target with the same low byte coincide and that a duplicate-free list of solutions has length at most 256. `CheckMessages.lean` checks padding and all eight digest words for each of the six appendix blocks. The four named targets are supplied as literal digest words. The Python check independently obtains them from hashlib.

The finite-width chord estimate following Theorem 5 and the real-valued spectral calculation have paper proofs. The package supplies the verification code for the published messages.

Correspondence: imafukka@proton.me
