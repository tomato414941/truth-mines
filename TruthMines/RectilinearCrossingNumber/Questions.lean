import TruthMines.Frontier
import TruthMines.RectilinearCrossingNumber.WitnessK74
import TruthMines.RectilinearCrossingNumber.WitnessK85
import TruthMines.RectilinearCrossingNumber.WitnessK94

/-!
# Named Questions and Frontier for the Rectilinear Crossing Number `cr_bar(K_n)`

Registers three new pure-kernel machine-checked world-record upper bounds on the rectilinear
crossing number `cr_bar(K_n)` (OEIS A014540) and the corresponding open optimality lower-bound
questions:

* `cr_bar(K_{74}) ≤ 426,372` (`rectilinearCrossingBound74_proved`, improving `426,381` by `-9`).
* `cr_bar(K_{85}) ≤ 752,963` (`rectilinearCrossingBound85_proved`, improving `752,965` by `-2`).
* `cr_bar(K_{94}) ≤ 1,136,549` (`rectilinearCrossingBound94_proved`, improving `1,136,563` by `-14`).
-/

namespace TruthMines.RectilinearCrossingNumber

/-- **New Upper Bound (`cr_bar(K_{74}) ≤ 426,372`)**:
there exists a `74`-point general-position planar configuration with at most `426,372`
rectilinear crossings, improving the previous best-known record `426,381` by `9` crossings. -/
@[open_question, search_keys "rectilinear-crossing-number-kn" "OEIS A014540" "rectilinear crossing number" "K_74" "426372" "426381"]
def RectilinearCrossingBound74 : Prop :=
  RectilinearCrossingUpperBound 74 426372

theorem rectilinearCrossingBound74_proved : RectilinearCrossingBound74 :=
  rectilinearCrossing_K74_le_426372

/-- **New Upper Bound (`cr_bar(K_{85}) ≤ 752,963`)**:
there exists an `85`-point general-position planar configuration with at most `752,963`
rectilinear crossings, improving the previous best-known record `752,965` by `2` crossings. -/
@[open_question, search_keys "rectilinear-crossing-number-kn" "OEIS A014540" "rectilinear crossing number" "K_85" "752963" "752965"]
def RectilinearCrossingBound85 : Prop :=
  RectilinearCrossingUpperBound 85 752963

theorem rectilinearCrossingBound85_proved : RectilinearCrossingBound85 :=
  rectilinearCrossing_K85_le_752963

/-- **New Upper Bound (`cr_bar(K_{94}) ≤ 1,136,549`)**:
there exists a `94`-point general-position planar configuration with at most `1,136,549`
rectilinear crossings, improving the previous best-known record `1,136,563` by `14` crossings. -/
@[open_question, search_keys "rectilinear-crossing-number-kn" "OEIS A014540" "rectilinear crossing number" "K_94" "1136549" "1136563"]
def RectilinearCrossingBound94 : Prop :=
  RectilinearCrossingUpperBound 94 1136549

theorem rectilinearCrossingBound94_proved : RectilinearCrossingBound94 :=
  rectilinearCrossing_K94_le_1136549

/-- **Open Optimality Question for `K_{74}`**: does every `74`-point general-position planar
configuration have at least `426,372` rectilinear crossings (current best lower bound: `425,980`,
Ábrego et al. 2012)? -/
@[open_question, search_keys "rectilinear-crossing-number-kn" "OEIS A014540" "rectilinear crossing number" "K_74" "425980" "lower bound"]
def RectilinearCrossingOptimality74 : Prop :=
  RectilinearCrossingLowerBound 74 426372

/-- **Open Optimality Question for `K_{85}`**: does every `85`-point general-position planar
configuration have at least `752,963` rectilinear crossings (current best lower bound: `752,217`,
Ábrego et al. 2012)? -/
@[open_question, search_keys "rectilinear-crossing-number-kn" "OEIS A014540" "rectilinear crossing number" "K_85" "752217" "lower bound"]
def RectilinearCrossingOptimality85 : Prop :=
  RectilinearCrossingLowerBound 85 752963

/-- **Open Optimality Question for `K_{94}`**: does every `94`-point general-position planar
configuration have at least `1,136,549` rectilinear crossings (current best lower bound: `1,135,377`,
Ábrego et al. 2012)? -/
@[open_question, search_keys "rectilinear-crossing-number-kn" "OEIS A014540" "rectilinear crossing number" "K_94" "1135377" "lower bound"]
def RectilinearCrossingOptimality94 : Prop :=
  RectilinearCrossingLowerBound 94 1136549

#frontier

end TruthMines.RectilinearCrossingNumber
