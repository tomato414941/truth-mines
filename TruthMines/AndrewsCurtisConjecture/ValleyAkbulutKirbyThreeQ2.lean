import TruthMines.AndrewsCurtisConjecture.ValleyAkbulutKirbyThreeQ1

/-!
# Quadrant `Q2` Closed-Valley Certificate (`cap = 17`) on `AK(3)` (`13_1`)
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

lemma ak3Cap17Q2_ok :
    checkTreeAll (checkValleyNode 17 ak3Cap17BST) ak3Cap17Q2 = true := by decide +kernel

end TruthMines.AndrewsCurtisConjecture
