# Arithmetic tensor sources from OpenAI

The Lean modules here come from the solution tree in
[openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI).
They retain their upstream namespaces, copyright notices and
[Apache License 2.0](LICENSE). The license in this directory applies to
these sources independently of the MIT license at the repository root.
A comment in each changed source marks the port to Lean and Mathlib v4.35.0.
The release used Lean v4.34.1 and Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The modules sit under `TruthMines.Core.OAI` in the existing Lake library.
A deterministic edit prefixes imports of `OAI.` modules with
`TruthMines.Core.` and adds a notice to each file it changes. There is
no umbrella import or dependency on the upstream Lake project. The arithmetic tensor intersection consists of 109 tensor modules,
15 arithmetic modules, 14 shared modules, `Basic` and `MatrixApprox.Defs`.
It is closed under imports. It includes the proof automation on which these
sources depend. No file comes from the comparator challenges.

## Reproducing the selection

Set `OPENAI_MATH` to a clean checkout of the linked revision. From the
Truth Mines root, run

```sh
python3 -E -B TruthMines/Core/OAI/closure.py "$OPENAI_MATH" --target shared --compare --list modules > shared.modules
python3 -E -B TruthMines/Core/OAI/closure.py "$OPENAI_MATH" --target shared --list files > shared.files
lake build $(cat shared.modules)
python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems --timeout 600 $(cat shared.files)
```

The script takes the intersection of the solution closures for ordinary
and effective abc together, ERH including its formal conjectures, the
Hoffman basis and Vojta. Use `--target abc`, `--target erh`, `--target hoffman`
or `--target vojta` to examine one closure. The upstream counts include
private imports and imports used only during elaboration. In particular,
counting only lines that begin with `import` or `public import` overlooks
`Arith.Scl.AppKey` and `Arith.Scl.Simplex` in the abc closure.

The digest is SHA-256 of the UTF-8 output of `--list hashes`, sorted by
module name, with one LF-terminated line per source. Each line contains
the upstream file's hex SHA-256, two spaces and its path relative to
`lean/`. Use `--compare` to check the local license and change notices and
to list every source with changes beyond the import relocation.
The `modules` and `files` lists use the local prefix. The `hashes` list
always refers to the unmodified upstream sources. Inspect the diffs and run the compiled
audit separately. A source comparison alone cannot establish soundness.

## Audit on Lean 4.35.0

The shared closure has 140 modules, 48,061 upstream lines and manifest SHA-256
`768bf5a9fee163ab52adfa70bffc0a497342cc4033e7c8edf43a2f3159d57041`.
The compiled audit reported 3,943 declarations across all 140 files,
with no missing reports and no axiom outside `propext`, `Classical.choice`
and `Quot.sound`. In the shared subset only four sources changed beyond the import relocation.
`Arith.Place.Defs` and `Arith.Place.Value` track algebra API changes,
`Shared.Batcher` adjusts a natural-number xor simplification, and
`Tensor.Diagonal.HostCargo` imports the order lemmas it uses.

## Periods and the two-path extension

The entry point for the [level-two](../../DeligneEulerSums/) and
[level-four](../../GaussianPeriods/) proofs
is `Transcendence.Proofs.HoffmanBasis`. In particular this supplies the
proof of `LoopD.DQual.assembled`, which transports polynomial relations.
Its upstream import closure including private imports has 704 modules,
205,666 lines and manifest SHA-256
`3d8e2947ae144c22cffdd00a89e088f2e512e5ca60bfb15f1c4e3dca096b8cf2`.
This includes the shared 140. The public release wrapper
`Transcendence.MixedTate.HoffmanBasis` is unnecessary here.

```sh
python3 -E -B TruthMines/Core/OAI/closure.py "$OPENAI_MATH" --target periods --compare --list files > periods.files
lake build TruthMines.Core.OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems --jobs 2 --timeout 600 $(cat periods.files)
```

Of the 704 modules, 673 agree byte-for-byte after applying only the
deterministic relocation. The comparison lists the other 31 files. Besides the four shared changes, the compatibility
edits concern imports, scoping, tactic behavior and library lemmas.
`Curves.Localization.CarrierSpec` now explicitly imports
`Batteries.Data.Fin.Fold` from Mathlib's existing dependencies.

Three files in `MixedTate/Actor/` also extend the mathematics of the
comparison. These modifications remain under Apache-2.0.

* `Transfer` retains both path displacements and the common specialization
  of auxiliary entries. The old one-path conclusion follows by forgetting
  the extra data.
* `Reflection` identifies the scaling character with the cyclotomic one.
* `Proof` carries the auxiliary entries through the frame argument and
  constructs the comparison at an ordinary base point, retaining the
  path to that point alongside the associator. The chart and transfer
  also work over a number field without requiring complex conjugation
  to fix the field.

Three files in `MixedTate/Hoffman/` support this change. `Actor` makes
the conjugation laws conditional with the original case as the default.
`Action` and `Orbit` keep the default where required and generalize the
remaining operations. These changes remain under Apache-2.0.

The original assembly theorems are still compiled. The new numerical
arguments and statements under `TruthMines/` use the repository MIT license.
