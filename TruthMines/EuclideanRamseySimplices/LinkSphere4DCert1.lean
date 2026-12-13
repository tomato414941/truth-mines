module

public import TruthMines.EuclideanRamseySimplices.LinkSphere4DChecker

/-!
# Pure-Kernel Certificate Band 1 for the 4D 600-Cell (`α = 20`)

Certifies unit norms, unit-chord adjacency, 2-generator `2I` quaternion left-translation words,
2-generator 24-element stabilizer words, Orbit 0/1/2 stabilizer invariance, Orbit 1/2 trees, and the
final 39-vertex clique cover.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EuclideanRamseySimplices

def tree600_1 : CliqueCoverTree :=
(.branch 1 (.leaf [[25, 27, 52, 54], [28, 38, 59, 65], [29, 47, 55, 69], [36, 46, 51, 57], [30, 39,
  63, 71], [31, 44, 53, 67], [37, 45, 49, 61], [2, 32, 56], [33, 60, 70], [3, 62], [5, 66], [6, 40],
  [7, 42]]) (.branch 30 (.leaf [[27, 40, 52, 66], [60, 62, 70, 95], [6, 16, 20, 45], [29, 37, 57, 69],
  [7, 17, 21, 47], [53, 59, 65], [25, 33, 56], [78, 87, 91], [79, 83, 94], [2, 18, 19], [31, 36,
  61], [42, 54], [3], [32], [55], [75], [90]]) (.branch 31 (.leaf [[2, 16, 17, 56], [27, 32, 60, 66],
  [6, 20, 22, 52], [23, 54, 62, 70], [28, 45, 49, 65], [51, 57, 69], [74, 82, 90], [75, 86, 95], [3,
  39, 59], [38, 47, 63], [79, 94], [7, 21], [25, 33], [40, 42], [91]]) (.branch 45 (.leaf [[25, 27,
  52, 54], [3, 22, 23, 62], [38, 46, 55, 59], [2, 18, 19, 60], [51, 69, 71], [7, 17, 21], [78, 87,
  91], [32, 42, 56], [74, 82, 90], [36, 83, 94], [44, 57], [5, 67], [70, 86], [33, 40], [66]])
  (.branch 36 (.leaf [[7, 21, 23, 54], [27, 33, 60, 70], [5, 18, 22, 66], [37, 39, 69, 71], [53, 55,
  63], [25, 32, 56], [79, 87, 95], [74, 86, 91], [28, 75, 82], [6, 16, 20], [40, 42], [3, 59], [44,
  49], [52, 62], [78]]) (.leaf [[25, 27, 52, 54], [60, 62, 66, 94], [5, 19, 23, 70], [2, 16, 17, 56],
  [6, 18, 22, 44], [29, 37, 57, 69], [38, 46, 55, 59], [78, 83, 90], [79, 87, 95], [74, 86, 91],
  [53, 65, 67], [3, 20, 21], [28, 75, 82], [39, 63, 71], [49, 51, 61], [7, 47], [33, 40], [32,
  42]]))))))

def tree600_2 : CliqueCoverTree :=
(.leaf [[56, 58, 64, 90], [52, 54, 62, 79], [6, 16, 18, 48], [7, 17, 19, 50], [1, 22, 23, 78], [29,
  31, 53, 55], [66, 83, 94], [60, 70, 95], [68, 87, 91], [44, 46, 74], [2, 36, 57], [37, 61, 71],
  [3, 63], [5, 67]])

def remCliques600 : List (List Nat) :=
[[48, 50, 56, 74], [2, 18, 19, 60], [52, 64, 66, 83], [1, 75, 82, 94], [3, 22, 23, 62], [54, 68, 70,
  87], [58, 78, 90], [16, 20, 91], [4, 17, 21], [57, 59, 65], [49, 61, 67], [51, 69, 71], [53, 55,
  63], [86, 95], [5], [6], [7], [79]]

theorem cell600_norms_and_adj_valid : checkNormsAndAdj600 = true := by decide +kernel
theorem cell600_left_trans_valid : checkLeftTrans600 = true := by decide +kernel
theorem cell600_stab_gens_valid : checkStabGens600 = true := by decide +kernel
theorem cell600_orb0_words_valid :
    checkOrbWords activeAfter0 96 orb600_0 orbWords600_0 = true := by decide +kernel
theorem cell600_orb1_words_valid :
    checkOrbWords activeAfterOrb0 24 orb600_1 orbWords600_1 = true := by decide +kernel
theorem cell600_orb1_tree_valid :
    checkCCTree (filterList (fun x => !(Nat.beq x 24) && !(fastAdj600 24 x)) activeAfterOrb0)
      18 tree600_1 = true := by decide +kernel
theorem cell600_orb2_words_valid :
    checkOrbWords activeAfterOrb1 28 orb600_2 orbWords600_2 = true := by decide +kernel
theorem cell600_orb2_tree_valid :
    checkCCTree (filterList (fun x => !(Nat.beq x 28) && !(fastAdj600 28 x)) activeAfterOrb1)
      18 tree600_2 = true := by decide +kernel
theorem cell600_rem_valid :
    checkLeafCover activeAfterOrb2 19 remCliques600 = true := by decide +kernel

end TruthMines.EuclideanRamseySimplices

end
