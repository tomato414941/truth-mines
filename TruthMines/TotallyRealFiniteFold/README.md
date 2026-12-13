# Finite-fold Diophantine representations over totally real integer rings

The target is a polynomial definition of each computably enumerable relation
over the integers of a totally real number field, with only finitely many
solutions in **all** auxiliary variables for each input. Denef's theorem
gives ordinary Diophantine definability of the rational integers in these
rings. The [single-fold theorem](../Core/NumberTheory/SingleFold/Main.lean)
from OpenAI Math, Family 242, controls witnesses ranging over the natural
numbers. To combine these results one needs a new way to restrict variables
to natural numbers without introducing infinite fibers.

This draft establishes the height estimate for that restriction.
[`elliptic_test`](WeakDescent.lean) works over every number field on
$y^2=x^3-25x$. A fixed finite set of translations detects the height of a
point. If no translation raises the logarithmic height by more than $t\ge0$,
the height is at most $(C+t)^2$. Conversely there are rational points of
height at least $a n^2-C$ for which every increase is at most $C(n+1)$.
[Binary descent](HeightWindow.lean) proves the estimate without choosing
generators of the Mordell–Weil group. The proof of finiteness modulo doubling
uses [ideal classes and units](SquareClasses.lean), so it needs no assumption
on the class number.

The remaining steps are to express the height test by polynomial conditions,
bound the indices in a pair of Pell equations, and control the number of
lifts of each natural number. The finite-fold representation theorem is
still a goal at this checkpoint.
