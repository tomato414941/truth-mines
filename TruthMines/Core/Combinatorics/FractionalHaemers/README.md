# Complementary fractional Haemers bound

`Basic.lean` gives the exact finite split matrix representation, cost infimum,
dimension estimates and representation operations used by MycielskiHaemers
and HaemersProduct. `FieldExtension.lean` restricts scalars through the
left multiplication matrices of a finite algebraic extension, and descends
each finite representation from an algebraic closure without altering its ratio.
The generalized Mycielski graph in [Mycielski.lean](../Mycielski.lean) is
also used directly by CapacityLift. The representation is the complementary
form of Bukh and Cox, Proposition 5, [arXiv:1802.00476](https://arxiv.org/abs/1802.00476).
