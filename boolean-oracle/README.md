# The Boolean hierarchy oracle problem

The [manuscript](Proof.md) gives a proposed solution to [Fortnow, Problem 5.4](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf). It constructs a recursive oracle with a finite Boolean hierarchy equal to DP and strictly below PH. The construction gives stronger uniform separations and uses two slots with independent locations. A single-query hypothesis would be a different assumption.

## Machine verification

The Lean proof is organized as follows.

* [Endpoint](../TruthMines/BooleanOracle/Endpoint.lean) proves the linear coefficient bound from a finite grid using Lagrange interpolation.
* [Selection](../TruthMines/BooleanOracle/Selection.lean) proves the relevant identities and degree bound for averaging over independent selectors.
* [Exchange](../TruthMines/BooleanOracle/Exchange.lean) proves that replacement on any fixed union of the adaptively chosen sets preserves uniform measure. The map exchanges two independent copies and need not be an involution.
* [Stability](../TruthMines/BooleanOracle/Stability.lean) gives `simultaneous_resampling`. It quantifies over a finite family of tests and varying masking rules. The hypothesis is an explicit aggregate approximation budget. The conclusion chooses one assignment for all tests. The bound for a test is conditional on its overlap at that assignment.
* [Queries](../TruthMines/BooleanOracle/Queries.lean) compares computations using a short positive certificate with those having a short certificate on both answers.
* [Slots](../TruthMines/BooleanOracle/Slots.lean) proves the two-slot coding, hiding, and error estimates. This includes the exact hitting probability of a fresh word.
* [Frame](../TruthMines/BooleanOracle/Frame.lean) advances the triangularity, dependency and error invariants through one layer. It compares a fixed variant with the reference at resampled words.
* [Network](../TruthMines/BooleanOracle/Network.lean) proves that every final variant has exactly its designated missing row, marks are unique and the final answers decode from the two slots.
* [Propagation](../TruthMines/BooleanOracle/Propagation.lean) advances the bounds on overlap and the number of changes per address.
* [Finite](../TruthMines/BooleanOracle/Finite.lean) gives `finite_coding`. Every short existential query and direct address agrees with the same reference for all but a bounded number of possible erased rows. The set of exceptional rows can depend on the address or query.
* [Randomized](../TruthMines/BooleanOracle/Randomized.lean) gives `randomized_lower`. Any distribution induced by uniform coins over computations with short transcripts has error strictly above one third on some legal variant, under the stated size inequality.
* [Coherent](../TruthMines/BooleanOracle/Coherent.lean) gives `coherent_lower`. The query is an address-controlled bit flip. The interleaved maps preserve Euclidean length and distance. The result allows every such machine of the stated number of queries and workspace, including the real-coordinate simulation of complex amplitudes.

The approximation hypothesis `Fits` in these three theorems is explicit. It involves the reference functions alone. The manuscript supplies that budget via the standard Fourier theorem for shallow circuits. The modules below also construct a single infinite oracle and state precisely what is required of the query families.

## Low-degree approximation

The following modules give a direct proof for the networks needed here. The finite budget no longer relies on an externally assumed approximation theorem.

* [Restriction](../TruthMines/BooleanOracle/Restriction.lean), [Packet](../TruthMines/BooleanOracle/Packet.lean) and [Compression](../TruthMines/BooleanOracle/Compression.lean) record a branch through the first live positive certificates, then prove recoverability of the original restriction.
* [Weight](../TruthMines/BooleanOracle/Weight.lean) and [Switching](../TruthMines/BooleanOracle/Switching.lean) prove a quantitative switching bound. A positive certificate of width at most w on each yes-input suffices. With all variables outside one random color fixed, the probability of failing to have width w certificates for **both** answers is at most 2⁻ʷ for a polynomial number of colors. The number of colors can be larger than in sharp switching lemmas.
* [Local](../TruthMines/BooleanOracle/Local.lean) turns two-sided certificates into a sum of local functions, with degree bounded by the product of the two certificate widths.
* [Walsh](../TruthMines/BooleanOracle/Walsh.lean) gives inversion, Parseval and vanishing of high-degree coefficients for local functions. [Buckets](../TruthMines/BooleanOracle/Buckets.lean) bounds the spectral tail of a function by the sum of the expected tails on the buckets of **any** partition of its input bits.
* [Spectral](../TruthMines/BooleanOracle/Spectral.lean), [Depth](../TruthMines/BooleanOracle/Depth.lean) and [Approximation](../TruthMines/BooleanOracle/Approximation.lean) handle layered positive tests and arbitrary input substitutions with short two-sided certificates. Truncation gives the mean absolute error estimate, and the local degree bound is preserved when grouping bits into words.
* [Wires](../TruthMines/BooleanOracle/Wires.lean) and [Reference](../TruthMines/BooleanOracle/Reference.lean) implement the complete family of probes as layered tests. Location comparisons are carried separately. Every intermediate board is covered, including tests of headers not yet written.
* [Budget](../TruthMines/BooleanOracle/Budget.lean) proves `short_fits`. It discharges `Fits` for arbitrary short queries and headers on a bit-word alphabet, subject only to a numerical inequality on the dimensions and parameters.

## Parameters and the finite theorem

* [Rates](../TruthMines/BooleanOracle/Rates.lean) and [Growth](../TruthMines/BooleanOracle/Growth.lean) derive a polynomial degree and a polynomial bound on the exceptional sets. For fixed depth and polynomial clock, the number of tests and addresses may be exponential in any polynomial.
* [Profile](../TruthMines/BooleanOracle/Profile.lean) proves `feasible_eventually`. The dimension inequalities hold simultaneously for all sufficiently large n. The accuracy parameter depends on the dimensions, before any choice of checks, headers or outer machine. `Feasible.coding` has no approximation hypothesis.
* [Outer](../TruthMines/BooleanOracle/Outer.lean) proves `Feasible.defeat`. On some legal assignment the error of the given outer machine exceeds 5/12. Its hypothesis `Controlled` on the acceptance map holds for both the randomized and coherent models, including after a rewiring of the input addresses.

## From finite boards to one oracle

* [Alphabet](../TruthMines/BooleanOracle/Alphabet.lean) defines binary keys, lengths, the two types of addresses and the `Library` of bounded query and header families. The admissible families need not be computable. [Extend](../TruthMines/BooleanOracle/Extend.lean) proves default extension of a legal prefix.
* [Window](../TruthMines/BooleanOracle/Window.lean) bounds the numbers of active keys. [Paint](../TruthMines/BooleanOracle/Paint.lean) installs a local board by replacing all positions of each represented row or slot.
* [Wiring](../TruthMines/BooleanOracle/Wiring.lean) proves that bounded direct and inner queries, including reads inside an inner query, give the same answers after translation. [Stage](../TruthMines/BooleanOracle/Stage.lean) proves the prefix-extension lemma `extend_defeating`.
* [Diagonal](../TruthMines/BooleanOracle/Diagonal.lean) proves `Oracle.diagonal`. For every such library and every countable list of observers with polynomially bounded access and the stated squared-change bound, there is one valid infinite table. Each observer makes error greater than 5/12 on arbitrarily long inputs, measured against the first bit of the unique missing row.

The general diagonal construction uses choice. The following refinement produces a computable table when the finite tests are computable.

## Effective search

* [Payload](../TruthMines/BooleanOracle/Payload.lean) encodes addresses by binary words and a fixed number of natural pairings. Every valid finite prefix can be represented by an ordinary bit list.
* [Search](../TruthMines/BooleanOracle/Search.lean) proves computability of the first successful choice by minimization followed by iteration in Mathlib's `Computable` model.
* [Effective](../TruthMines/BooleanOracle/Effective.lean) gives `Oracle.recursive_diagonal`. The input supplies computable finite legality and agreement tests, the observer clock and a gap test distinguishing errors above 5/12 from errors at most 1/3. No input supplies a good extension, a bound on the search or an approximation to the final oracle. The resulting table is recursive on the structured address representation. Every observer still exceeds one third error infinitely often.

## Collapse and strict separation

Here the languages are sets of ordinary finite binary words. The class definitions use reductions to complete languages. The two parameters are any library of bounded positive and deterministic tests and any countable family of maps with polynomial output-length bounds. They need not satisfy any closure, universality or hardness assumptions.

* [Tags](../TruthMines/BooleanOracle/Tags.lean), [Requests](../TruthMines/BooleanOracle/Requests.lean) and [Tagged](../TruthMines/BooleanOracle/Tagged.lean) construct two languages from a library. Their fixed tags include occupancy, row tests and Boolean operations. Parsing has explicit length guards. The original families remain accessible by a one-bit tag.
* [Tally](../TruthMines/BooleanOracle/Tally.lean) proves the uniqueness of the suffix witnessing the correct answer, the absence of a suffix for the wrong bit, and unambiguity of the inner row test. This includes nonunary inputs.
* [Reductions](../TruthMines/BooleanOracle/Reductions.lean) closes the seed maps under fixed encodings. The grammar has a total enumeration and polynomial output lengths.
* [Boolean](../TruthMines/BooleanOracle/Boolean.lean) proves that, on every valid table, the full Boolean closure of the inner reductions equals their differences, their complemented differences, differences of slot tests, and the header reductions. The same statement about differences holds for any class between the slots and the inner reductions.
* [Hierarchy](../TruthMines/BooleanOracle/Hierarchy.lean) adds bounded projections with a fixed integer exponent to the Boolean operations. The tally language and its complement require just one projection each. The observer enumeration includes every header reduction.
* [Separation](../TruthMines/BooleanOracle/Separation.lean) proves `Oracle.separation` for every choice of parameters. On a single table, the collapse holds, the Boolean closure is strictly contained in the hierarchy with projections, and every header reduction disagrees with the tally witness infinitely often. Other prescribed observers fail on arbitrarily long inputs too. The variant `Oracle.recursive_separation` gives a recursive table under the finite computability assumptions of Effective.

## Binary machine specialization

The entry point is [World](../TruthMines/BooleanOracle/World.lean). In particular, `Stack.world` asserts existence without any parameters or hypotheses.

* [Binary](../TruthMines/BooleanOracle/Binary.lean) interprets membership in a binary language. Each valid location is reachable by a query of exactly the advertised length. The slot and raw occupancy tests have at most one accepting binary location on valid tables.
* [Stack](../TruthMines/BooleanOracle/Stack.lean) defines binary programs with numbered lines, stacks, jumps, one guess or coin bit per step, and direct and inner membership queries. [Transcript](../TruthMines/BooleanOracle/Transcript.lean) proves the length bound and the certificate bound for an actual adaptive execution.
* [Universal](../TruthMines/BooleanOracle/Universal.lean) supplies the two bounded problems and the reductions. For every program and exponent, wrapping the input with the program and clock reduces nondeterministic and deterministic acceptance to the corresponding tagged language. Every clocked transducer is among the seed maps.
* [Paths](../TruthMines/BooleanOracle/Paths.lean) sets unused choices to zero without affecting any configuration. This gives a single string per computation path. [Unambiguous](../TruthMines/BooleanOracle/Unambiguous.lean) proves that the difference of two languages with unique accepting certificates suffices. The witness and its complement each have an unambiguous projection of a negative answer to an unambiguous test.
* [Experiments](../TruthMines/BooleanOracle/Experiments.lean) handles every randomized program and exponent. It also translates finite coherent algorithms with addresses labelled by binary queries into observers. [World](../TruthMines/BooleanOracle/World.lean) combines the results. `Stack.quantum_world` adds an arbitrary countable list of such circuit families. `Stack.recursive_world` obtains a recursive oracle if the specified finite tests are computable.

The manuscript gives the model comparison with ordinary polynomial-time machines, the choice of a countable uniform gate family, and the algorithms for the finite tests. Those translations and the particular computability instances are separate from the Lean proofs.
