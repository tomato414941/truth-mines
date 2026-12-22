# Forward addition of two supplied binary words

This early foundation Draft targets [Ladner and Fischer, *Parallel Prefix
Computation*, J. ACM 27 (1980), §4, observation (1)](https://doi.org/10.1145/322217.322232).
For every positive width n, the proposed single hardware graph produces
the ordinary n low sum bits and the final carry of two **supplied**
`BitVec n` operands, with zero incoming carry. The published bounds are
at most **14n binary gates** and physical depth at most **2⌈log₂ n⌉+2**.
The [explicit target](Target.lean), `SuppliedBinaryAdder`, is a
proposition, **not yet proved** in this initial revision.

The graph is the existing [scalar-free arithmetic gate array](../README.md)
over `ZMod 2`: one addition is one Boolean XOR, and one multiplication is
one Boolean AND. The published numerical bounds are for these binary gates;
no equivalence to the size of an AND-only array is claimed. Standard
`BitVec` addition and numerical carry give the output specification. No
conversion of arbitrary state machines or formula-solving machinery is
part of this module.

**Verified pieces.** [Carry](Carry.lean) proves the ordered
generate/propagate combination and its agreement at every width with
the standard carry and sum of the two words. Digit zero may use the
known zero incoming carry. [Marked](Marked.lean) proves that the n−1
nontrivial ordered prefix outputs give n−1 *distinct real gate indices*
whose source words contain digit zero. It counts physical gates rather
than copies of words.

**Remaining assembly.** Start with the [proved ordered-prefix
network](../Prefix/README.md). Represent a known-zero propagate by
absence of a wire. A general pair combination uses at most three gates
in two levels; a gate containing digit zero saves a multiplication.
Input generate/XOR preparation takes 2n gates; the first sum bit is
already present, so the sum readout needs at most n−1 more. The proof
must realize those savings in the existing actual gate array while
preserving its physical horizon; identities of Boolean functions alone
do not establish the target.
