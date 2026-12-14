import TruthMines.AndrewsCurtisConjecture.ExactPeakSBMTwoQ1

/-!
# Quadrant `Q2` Closed-Valley Certificate on `14_2 = solitarBurnsMacedonska 2 2`
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

lemma sbm22Cap20Q2_ok :
    checkTreeAll (checkValleyNode 20 sbm22Cap20BST) sbm22Cap20Q2 = true := by decide +kernel

end TruthMines.AndrewsCurtisConjecture
