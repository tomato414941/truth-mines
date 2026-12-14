import TruthMines.AndrewsCurtisConjecture.ChiralValleyTwistedBSX2E2

/-!
# Octant `E3` Closed-Valley Certificate (`cap = 22`) on `X2 = T(1, 2; 3, 1)`
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

lemma x2Cap22E3_ok :
    checkTreeAll (checkValleyNode 22 x2Cap22BST) x2Cap22E3 = true :=
  checkTreeAll_fast_to_std 22 x2Cap22BST x2Cap22E3 (by decide +kernel)

end TruthMines.AndrewsCurtisConjecture
