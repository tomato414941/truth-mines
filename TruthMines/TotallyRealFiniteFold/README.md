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

[PositiveForm](PositiveForm.lean) proves that a single positive definite
diagonal form represents precisely the totally nonnegative integers, with
finite fibers. Multiplication by a unit square balances the embeddings.
A fixed cone of totally positive integers then contains every balanced
element. Rounding the coefficients down gives only finitely many possible
remainders. The four-square theorem absorbs the resulting nonnegative
integer coefficients, and the inverse unit can be folded into each variable.

[Representative](Representative.lean) bounds the local sizes of integral
projective representatives in terms of height. [Chord](Chord.lean) encodes
translations by polynomial equations above the heights of the finitely
many test directions. [Primitive](Primitive.lean) supplies rational points
with bounded Bézout certificates.

The [height test](Window.lean) gives a relation between two algebraic
integers $J,H$. If every conjugate of $J$ is at most $L$ with $L\ge 1$,
every conjugate of $H$ lies between 1 and $\exp(B(1+\log L)^2)$.
If $J$ is at least $\exp(B(n+1))$ everywhere then some such $H$ is
at least $\exp(a n^2)$ everywhere. Here $B\ge1$ and $a>0$ depend only on
the field. [WindowPolynomial](WindowPolynomial.lean) proves that the
relation has a finite-fold definition by a single polynomial.

The remaining task at this checkpoint is to couple the height test to
Pell equations and prove that the complete natural-number predicate
has finite fibers.
