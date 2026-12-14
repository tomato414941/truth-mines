import TruthMines.AndrewsCurtisConjecture.ExactPeakSBMTwoTree

/-!
# Quadrant `Q1` Closed-Valley Certificate on `14_2 = solitarBurnsMacedonska 2 2`
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

lemma sbm22Cap20Q1_ok :
    checkTreeAll (checkValleyNode 20 sbm22Cap20BST) sbm22Cap20Q1 = true := by decide +kernel

end TruthMines.AndrewsCurtisConjecture
