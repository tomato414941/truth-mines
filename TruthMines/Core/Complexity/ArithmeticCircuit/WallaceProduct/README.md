# Wallace's forward product of two supplied unsigned words

This is an early [Track 7 foundation
Draft](../../../FOUNDATIONS.md#7-complexity-classes-circuits--lower-bound-tools-circuit-and-proof-complexity).
It targets the carry-save multiplication from
[C. S. Wallace, *A Suggestion for a Fast Multiplier*,
IEEE Transactions on Electronic Computers (1964), pp. 14–15,
“Lines of Approach” and “A Proposed Design”](https://www.ece.ucdavis.edu/~vojin/CLASSES/EPFL/Papers/1_Wallace_mult.pdf).
The mathematical result is established prior art. The intended
formalization works directly with the shared, physically counted
division-free circuit already used by the parallel binary adder.

**Unproved complete circuit target.** [`SuppliedWallaceProduct`](Target.lean)
requires a single scalar-free graph for each positive supplied width n.
It produces all 2n bits of the ordinary unsigned product of two given
words. On the existing XOR/AND arithmetic DAG its size is at most
12n²+28n+1 and its physical depth is at most 8⌈log₂(2n)⌉+3.
These are proposed upper bounds for this realization, not an assertion
that the original paper gives these same constants. The scope is only
the ordinary product of the two supplied inputs, not division, encoded
input recovery, or another gate basis.

**Verified core mathematics.** The two Boolean outputs of a Wallace
carry-save cell preserve the sum of three supplied bits. At fixed
width the actual carry shift retains the numerical sum whenever it
fits. The numerical capacity of 2n bits is enough for any pair of
unsigned n-bit operands. In the row-count model each round replaces
independent triples by pairs. Two rounds halve the excess over two.

**Concrete proof plan.** Lay out the ordinary left-shifted partial
products. Annotate each real wire with its value on given operands,
reuse the established scalar-free XOR/AND constructors, and form
each independent triple with five gates per bit, in up to three
physical layers. Reuse a single computed zero for padding and shifts.
Bound the work by the total number of rows removed; bound the horizon
by the number of parallel rounds, not by the sequence of appended
gates. Finally splice the [already verified parallel binary
adder](../BinaryAddition/README.md) into the same array and use the
existing physical splice timing lemma. Its low 2n outputs are the
whole unsigned product, since the product fits at that width. The
physical assembly and end-to-end theorem remain to be proved in this Draft.
