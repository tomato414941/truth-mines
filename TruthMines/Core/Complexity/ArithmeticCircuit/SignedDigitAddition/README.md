# Carry-free addition in generalized signed-digit representations

This foundation item belongs to [Track 7, `circuit-and-proof-complexity`,
item 2](../../../FOUNDATIONS.md#7-complexity-classes-circuits--lower-bound-tools-circuit-and-proof-complexity).
It formalizes the two-stage addition of **two supplied words** in
[B. Parhami, IEEE Transactions on Computers 39 (1990), §III,
Algorithm 1 and Theorem 1](https://ccdc.ece.ucsb.edu/Faculty/Parhami/pubs_folder/parh90-ieeetc-gsd-red-numb.pdf#page=4).
No external open-problem result is claimed.

[Classification](Classification.lean) proves the published exact
applicability on the entire digit interval `[-a,b]`. With a radix r≥2,
nonnegative a and b, and positive redundancy ρ=a+b+1−r, the algorithm
is applicable iff r>2 and ρ≥2, with ρ≥3 required when a=1 or b=1.
This necessity applies to **this particular range-safe local rule**
with an incoming transfer interval, not to other ways to add.
[Transfer](Transfer.lean) constructs one such rule explicitly; its
choice depends only on the current supplied position sum.
[Words](Words.lean) proves that simultaneous adjacent readout yields
valid digits and their exact untruncated numerical sum, with a high
digit and with no transfer feeding the choice of another transfer.

**Unfinished circuit realization.** [`CarryFreeCircuit`](CircuitTarget.lean)
is a proposition, not yet proved in this initial Draft. For each fixed
radix and alphabet, pairwise products of the two one-hot input digit
encodings select precisely the actual given digit pair. The existing
weighted combination circuit will read the interim and transfer values
on those products. Independent lanes will reuse the existing arithmetic
DAG splice operation, and one final addition per output will connect its
own interim digit, its neighbor's outgoing transfer, or the specified
zero at a boundary. The proof must certify physical work linear in
the word width and a physical horizon depending on the alphabet alone.

The one-hot encoding, standard supplied-bit encoding and `MultiCircuit`
are explicit; the result does not price a conversion into that encoding
or claim a new arithmetic algorithm. The ordinary binary adder already
on main computes a different, nonredundant representation and is not
modified.
