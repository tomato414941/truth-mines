# Forward parallel prefix products

This is an early foundation Draft for [Ladner and Fischer, *Parallel Prefix
Computation*, J. ACM 27 (1980), §2](https://doi.org/10.1145/322217.322232).
It concerns **forward evaluation on given inputs** in the circuit normal-form
part of the existing circuit-and-proof-complexity track.

## Target, not yet proved

[`ParallelPrefixEvaluation K`](Semantics.lean) is an explicit **unproved
proposition**, not a completed statement of this Draft. For every nonempty
input of width n, it asks for one real scalar-free product gate array with
one output per prefix, **strictly fewer than 4n product gates**, and actual
depth **exactly ⌈log₂ n⌉**. The formal word on output i must be the ordered
list of the first i+1 input names. Concatenation retains order even for
noncommutative input products; in particular, testing only conjunction on
Boolean variables would not certify the general statement. The primitive
graph is the existing `CircuitDag` / `MultiCircuit`, not a new cost model.

## What is already verified

* [Semantics](Semantics.lean) checks ordered words of actual wires against
  the original formal polynomial evaluation for multiplication-only circuits
  with no scalar wires; the physical arrival of a wire bounds its word length.
* [Bounds](Bounds.lean) defines the exact size recurrences for the tight
  and one-extra-layer variants. The two independent linear estimates hold
  **for every positive width**, not just powers of two. It also checks the
  exact integer half-size clock step.
* [Batch](Batch.lean) realizes any list of pass-through and binary-product
  requests on one pre-existing physical array, preserving **both** the word
  and earliest arrival for every returned port. Unrelated outputs in a
  batch do not wait for each other.

## Remaining constructive proof

The tight construction divides the actual input into a ceiling left half
and floor right half. The left block is allowed one extra layer except on
its last port; that port is prepended to every tight right prefix. The
relaxed construction groups consecutive pairs (an odd final input is carried
unchanged), scans them in tight mode, and fills the missing positions on
the actual wires. Source words, bounds on all ports, and a sharper bound on
the last port must be maintained simultaneously. The physical assembly
and its final all-width theorem are not yet claimed. No layout/area or
fan-out estimate is part of this result.
