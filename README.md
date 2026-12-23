# One bit for partially entangled qubit pairs

[Paper](output/pdf/N18-5035.pdf) · [Main theorem](N18Main.lean#L17) · [Axiom audit](output/verification-5035.txt) · [Earlier 3/5 proof, without `native_decide`](https://github.com/Kuprel/oqm-n18) · [Open Quantum Problems N18](https://openquantumproblems.com/p/N18)

**Partial progress on N18.** For every **0.5035 ≤ p ≤ 1**, shared randomness and at most one bit from Alice to Bob reproduce exactly the joint outcomes of all local projective measurements with finitely many outcomes on

```math
|\psi_p\rangle=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle .
```

**The interval 1/2 < p < 0.5035 is still open.** This extends our [earlier result for 3/5 ≤ p < 1](https://github.com/jpbruneton/open_quantum_problems/issues/163).

**The Lean proof uses `native_decide` for p < 0.59.** There it relies on 16,331 finite computations run by compiled code, so it trusts Lean's compiler and GCC as well as Lean's kernel. For p ≥ 0.59 it needs only the kernel and the three standard axioms. See [what the proof trusts](#what-the-proof-trusts).

```lean
theorem N18.one_bit_from_5035 {p : ℝ} (hp : 5035/10000 ≤ p) (hq : p ≤ 1) : Quantum.ProjectiveOneBit p
```

[`ProjectiveOneBit`](N18/Projective.lean#L32) is unchanged from the earlier submission. It asks for one probability law and one protocol that work for every pair of settings. [`question_iff_below_5035`](N18Main.lean#L27) says that N18 is now equivalent to its restriction to 1/2 < p < 0.5035.

## What the proof trusts

| Range of p | Bob's tables | `native_decide` checks | Lean theorem |
| --- | --- | ---: | --- |
| [0.5035, 0.53] | Two reply shapes | 13,725 | [`simulated`](N18/Radial/ChartLatitudeDescentGEnd.lean#L7) |
| [0.53, 0.535] | Two reply shapes, second pair law | 1,701 | [`fifty_three_hundredths_projective`](N18/Radial/ChartOuterHigh.lean#L7) |
| [0.535, 0.57] | Signs and majorities of three signs | 815 | [`one_hundred_seven_two_hundredths_projective`](N18/Majority/Result535.lean#L13) |
| [0.57, 0.59] | Signs, two harmonics | 90 | [`fifty_seven_hundredths_projective`](N18/Harmonic/Result.lean#L33) |
| [0.59, 0.60] | Signs, three products | 0 | [`fifty_nine_hundredths_projective`](N18/Triple/Result.lean#L52) |
| [0.60, 1) | Signs, coupled or independent offers | 0 | [`three_fifths_projective`](N18/Coupled/Result.lean#L33) |
| 1 | Product state | 0 | [`closed_ends_projective`](N18/Radial/ChartClosedEnds.lean#L28) |

From p = 0.59 up, the proof uses only Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`. Below that it also uses 16,331 finite computations run by `native_decide`. **These trust Lean's compiler**, and Lean records each one as an axiom. They were run from C code that Lean generated and GCC compiled, so they trust GCC too.

There is no `sorry`, no added axiom and no compiler override in the sources.

After the build, Lean's kernel checked the stored proofs of all 19,384 project modules again: 17,988 in one run, 1,394 in an earlier run, and the last two, including the main theorem, on their own. It accepted every declaration. These runs take the `native_decide` results as axioms. The [verification record](output/verification-5035.txt) has the details.

**Not done:** a rebuild of this package from scratch in one run, and any review by someone outside the project.

## Check it

This needs only Python 3.9 or newer and takes a few seconds.

```sh
python3 -B check_5035.py
```

It compares every file here with its SHA-256 in [`modules.txt`](modules.txt), looks for `sorry`, added axioms and compiler overrides, and confirms that the 7,375 proved [boxes](boxes.txt) cover the rectangle needed for 0.5035 ≤ p ≤ 0.53. It does not run Lean.

This repository holds 5,332 of the 19,384 modules. The other 14,052 are generated tables, and 870 modules also read 989 [text files](inputs.txt) of numbers. These come to 3 GB, so they are in one archive in the [n18-5035 release](https://github.com/Kuprel/oqm-n18-computational/releases/tag/n18-5035):

| Archive | Download | Unpacked | SHA-256 |
| --- | ---: | ---: | --- |
| `n18-5035-files.tar.zst` | 1.74 GB | 3.02 GB | `0855863210bb037696d1f99751f9078e649eaa786eab7dfecd36fbc8ec3741a5` |

Unpack it in the repository folder and check everything, which takes about a minute:

```sh
tar --zstd -xf n18-5035-files.tar.zst
python3 -B check_5035.py --data .
```

With those files in place, a full rebuild is `lake exe cache get` and then `lake build N18Main`. We have not run it. Our checks used precompiled versions of the checking programs, and without them many steps would be very slow.

The [3/5 result](https://github.com/Kuprel/oqm-n18) has its own repository, which needs none of these large files. Its [proof guide](https://github.com/Kuprel/oqm-n18/blob/main/PROOF.md) also explains the argument that all ranges share.

## Files

- [`N18Main.lean`](N18Main.lean) states the theorem. [`AuditMain.lean`](AuditMain.lean) lists the axioms behind it.
- [`N18/Radial`](N18/Radial) holds the proof for p ≤ 0.535, [`N18/Majority`](N18/Majority), [`N18/Harmonic`](N18/Harmonic), [`N18/Triple`](N18/Triple) and [`N18/Coupled`](N18/Coupled) the ranges above it.
- The files are exactly those that Lean checked. Many have working names, such as `ChartLatitudeMeridianStop`, because renaming them would mean checking everything again. The [paper](output/pdf/N18-5035.pdf) links each step of the argument to its file and line.

## Credits

Brett Kuprel directed the work. OpenAI Codex and Anthropic's Claude searched the literature, developed the arguments and certificates, wrote the Lean proofs and checking programs, and ran the checks. Claude wrote the 0.5035 paper. The [qubit measurement reduction](N18/Quantum.lean#L12) adapts the earlier files `Qubit.lean`, `Measurement.lean` and `WernerProjectors.lean`.
