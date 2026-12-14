import TruthMines.AndrewsCurtisConjecture.RankTwoWhiteheadAndPeakObstructions

/-!
# Segmented Cyclic-Cap Replay and Exact Minimal Cyclic Peak (`= 18`) on `X1`

Certifies the `223`-state closed cyclic Andrews–Curtis valley at `cap = 17` (`checkClosedCyclicValley`,
allowing arbitrary unbounded free-group conjugations `AC3` via `shell_dichotomy_word`) together with
segmented atomic `cap = 18` replays (`383` and `320` moves), determining the **exact** minimal cyclic
total-length peak `18` (`+4` above initial length `14`) in `FreeGroup (Fin 2)` for:

- `exact_minimal_cyclicPeak_length14CensusX1_autSwap`: `X1 ↔ applyAut autSwap X1`.
- `exact_minimal_cyclicPeak_length14CensusX1_block2`: `X1 ↔ length14CensusX1Block2`.
- `not_acEquivBoundedCyclic_17_length14CensusX1_trivial`: cyclic peak `≥ 18` to `trivialPresentation 2`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

private abbrev lx : LetterTwo := letX
private abbrev lX : LetterTwo := letXi
private abbrev ly : LetterTwo := letY
private abbrev lY : LetterTwo := letYi
private abbrev vL : ValleyBST := ValleyBST.leaf
private abbrev vN : ValleyBST → ℕ → WordPair → ValleyBST → ValleyBST := ValleyBST.node

private lemma pair_ext2 {P Q : BalancedPresentation 2}
    (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  funext i; fin_cases i
  · exact h0
  · exact h1

private lemma eval_lx_triv0 : evalWord [lx] = trivialPresentation 2 0 := by
  change genX * 1 = FreeGroup.of 0
  rw [mul_one]; rfl

private lemma eval_ly_triv1 : evalWord [ly] = trivialPresentation 2 1 := by
  change genY * 1 = FreeGroup.of 1
  rw [mul_one]; rfl

/-- Segmented pure-kernel cyclic-cap replay avoiding deep single-recursion unfolding. -/
def checkAtomicCyclicSegments (maxCyc : ℕ) :
    WordPair → List (List AtomicMove × WordPair) → WordPair → Bool
  | p, [], target => withinCyclicCap maxCyc p && beqPair p target
  | p, (ms, chk) :: rest, target =>
    checkAtomicCyclicReplay maxCyc p ms chk &&
      checkAtomicCyclicSegments maxCyc chk rest target

lemma acEquivBoundedCyclic_trans {r : ℕ} {cap : ℕ} {P Q R : BalancedPresentation r}
    (h1 : ACEquivBoundedCyclic cap P Q) (h2 : ACEquivBoundedCyclic cap Q R) :
    ACEquivBoundedCyclic cap P R := by
  induction h1 with
  | refl _ _ => exact h2
  | step hP hs _ ih => exact ACEquivBoundedCyclic.step hP hs (ih h2)

theorem acEquivBoundedCyclic_of_checkAtomicCyclicSegments (maxCyc : ℕ) :
    ∀ (p : WordPair) (segs : List (List AtomicMove × WordPair)) (target : WordPair),
      checkAtomicCyclicSegments maxCyc p segs target = true →
      ACEquivBoundedCyclic maxCyc (evalPair p) (evalPair target)
  | p, [], target, h =>
    acEquivBoundedCyclic_of_checkAtomicCyclicReplay maxCyc p [] target h
  | p, (ms, chk) :: rest, target, h => by
    unfold checkAtomicCyclicSegments at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hSeg, hRest⟩
    exact acEquivBoundedCyclic_trans
      (acEquivBoundedCyclic_of_checkAtomicCyclicReplay maxCyc p ms chk hSeg)
      (acEquivBoundedCyclic_of_checkAtomicCyclicSegments maxCyc chk rest target hRest)


/-! ### Exact Minimal Cyclic Peak `18` on `X1` (`length14CensusX1`) -/

private def x1Cap17BST : ValleyBST :=
  (vN (vN (vN (vN (vN (vN (vN vL 22589191039761952826852 ([ly,ly,ly,lx,lx,lx,lx],[lY,lx,ly,ly,lx,ly,lx]) (vN vL 22589191039761952826936 ([ly,ly,ly,lx,lx,lx,lx],[ly,ly,lx,lY,lx,ly,lx]) vL))
  22589191039761952899857 ([ly,ly,ly,lx,lx,lx,lx],[lY,lX,ly,lX,ly,lx,lx,lx]) (vN (vN vL 22589191039761952899881 ([ly,ly,ly,lx,lx,lx,lx],[ly,lX,lY,lX,ly,lx,lx,lx]) vL) 22589191039761952900481
  ([ly,ly,ly,lx,lx,lx,lx],[ly,lX,ly,lX,lY,lx,lx,lx]) (vN vL 22589191039761953478067 ([ly,ly,ly,lx,lx,lx,lx],[lY,lY,lx,ly,ly,lx,ly,ly,lx]) vL))) 22589191039761953484127
  ([ly,ly,ly,lx,lx,lx,lx],[lY,lx,lY,lx,ly,ly,ly,ly,lx]) (vN (vN vL 22589191039761955278092 ([ly,ly,ly,lx,lx,lx,lx],[lY,lY,lX,ly,ly,lX,ly,lx,lx,lx]) (vN vL 22589191039761955278836
  ([ly,ly,ly,lx,lx,lx,lx],[ly,ly,lX,lY,lY,lX,ly,lx,lx,lx]) vL)) 22589191039761955280592 ([ly,ly,ly,lx,lx,lx,lx],[lY,lY,lX,ly,lX,ly,ly,lx,lx,lx]) (vN (vN vL 22589191039761955280756
  ([ly,ly,ly,lx,lx,lx,lx],[ly,lX,lY,lY,lX,ly,ly,lx,lx,lx]) vL) 22589191039761955299336 ([ly,ly,ly,lx,lx,lx,lx],[ly,ly,lX,ly,lX,lY,lY,lx,lx,lx]) (vN vL 22589191039761955299356
  ([ly,ly,ly,lx,lx,lx,lx],[ly,lX,ly,ly,lX,lY,lY,lx,lx,lx]) vL)))) 23057277170632332694513 ([lY,lY,lY,lY,lx,lx,lx],[lY,lX,lY,lx,lY,lx,lx]) (vN (vN (vN vL 23057277170632332694633
  ([lY,lY,lY,lY,lx,lx,lx],[lY,lx,lY,lX,lY,lx,lx]) (vN vL 23057277170632332803398 ([lY,lY,lY,lY,lx,lx,lx],[lY,lY,lY,lX,ly,lx,ly,lx]) vL)) 23057277170632332804262
  ([lY,lY,lY,lY,lx,lx,lx],[ly,lX,lY,lY,lY,lx,ly,lx]) (vN (vN vL 23057277170632332806398 ([lY,lY,lY,lY,lx,lx,lx],[lY,lY,lY,lx,ly,lX,ly,lx]) vL) 23057277170632333163388
  ([lY,lY,lY,lY,lx,lx,lx],[lY,lX,lY,lX,lY,lx,lx,lx,lx]) (vN vL 23057277170632333196587 ([lY,lY,lY,lY,lx,lx,lx],[ly,lX,lX,ly,lX,lX,ly,lx,lx]) vL))) 23057277170632335277773
  ([lY,lY,lY,lY,lx,lx,lx],[lY,lY,lY,lX,lX,ly,lx,ly,lx,lx]) (vN (vN vL 23057277170632335282337 ([lY,lY,lY,lY,lx,lx,lx],[ly,lX,lX,lY,lY,lY,lx,ly,lx,lx]) (vN vL 23057277170632335290773
  ([lY,lY,lY,lY,lx,lx,lx],[lY,lY,lY,lx,ly,lX,lX,ly,lx,lx]) vL)) 23057277170632335291757 ([lY,lY,lY,lY,lx,lx,lx],[ly,lx,lY,lY,lY,lX,lX,ly,lx,lx]) (vN (vN vL 23057277170632335309013
  ([lY,lY,lY,lY,lx,lx,lx],[lY,lX,lY,lX,lX,ly,ly,ly,lx,lx]) vL) 23057277170632335372213 ([lY,lY,lY,lY,lx,lx,lx],[lY,lX,lX,ly,ly,ly,lX,lY,lx,lx]) (vN vL 24164081815054905796847
  ([lY,lx,ly,lX,ly,lx,lx],[ly,lX,lY,lY,lX,ly,lx]) vL))))) 24164081815054905869097 ([lY,lx,ly,lX,ly,lx,lx],[ly,lX,lY,lX,ly,lx,lx,lx]) (vN (vN (vN (vN vL 24164081815054905875408
  ([lY,lx,ly,lX,ly,lx,lx],[lY,lY,lx,ly,ly,ly,lx,lx]) (vN vL 24164081815054905906468 ([lY,lx,ly,lX,ly,lx,lx],[lY,lx,lY,lx,ly,ly,ly,lx]) vL)) 24164081815054906258547
  ([lY,lx,ly,lX,ly,lx,lx],[ly,lX,lX,ly,lx,lx,lx,lx,lx]) (vN (vN vL 24164081815054906266018 ([lY,lx,ly,lX,ly,lx,lx],[lY,lx,lx,ly,ly,ly,lx,lx,lx]) vL) 24164081815054906294922
  ([lY,lx,ly,lX,ly,lx,lx],[ly,lX,lX,lY,lY,lX,ly,lx,lx]) (vN vL 24164081815054906437858 ([lY,lx,ly,lX,ly,lx,lx],[lY,lY,lY,lX,ly,ly,lX,ly,lx]) vL))) 24164081815054908211697
  ([lY,lx,ly,lX,ly,lx,lx],[ly,lX,ly,ly,lx,lx,lx,lx,lx,lx]) (vN (vN vL 24164081815054908218672 ([lY,lx,ly,lX,ly,lx,lx],[ly,lX,lX,lY,lX,ly,lx,lx,lx,lx]) (vN vL 24164081815054908375223
  ([lY,lx,ly,lX,ly,lx,lx],[lY,lX,lY,lx,ly,ly,lx,ly,lx,lx]) vL)) 24164081815054908394572 ([lY,lx,ly,lX,ly,lx,lx],[ly,lX,ly,lx,lY,lY,lX,ly,lx,lx]) (vN (vN vL 24164081815054908453027
  ([lY,lx,ly,lX,ly,lx,lx],[ly,ly,lx,lY,lX,ly,lx,lY,lx,lx]) vL) 24164081815054909029068 ([lY,lx,ly,lX,ly,lx,lx],[lY,lx,ly,lX,lY,lX,ly,lx,ly,lx]) (vN vL 24745154253376756672751
  ([ly,lX,ly,lx,lY,lx,lx],[ly,lX,lY,lY,lX,ly,lx]) vL)))) 24745154253376756745001 ([ly,lX,ly,lx,lY,lx,lx],[ly,lX,lY,lX,ly,lx,lx,lx]) (vN (vN (vN vL 24745154253376756754856
  ([ly,lX,ly,lx,lY,lx,lx],[ly,ly,ly,lx,lY,lY,lx,lx]) (vN vL 24745154253376756782372 ([ly,lX,ly,lx,lY,lx,lx],[lY,lx,lY,lx,ly,ly,ly,lx]) vL)) 24745154253376757134451
  ([ly,lX,ly,lx,lY,lx,lx],[ly,lX,lX,ly,lx,lx,lx,lx,lx]) (vN (vN vL 24745154253376757143606 ([ly,lX,ly,lx,lY,lx,lx],[ly,ly,ly,lx,lx,lY,lx,lx,lx]) vL) 24745154253376757169626
  ([ly,lX,ly,lx,lY,lx,lx],[ly,lX,lY,lY,lX,lX,ly,lx,lx]) (vN vL 24745154253376757328937 ([ly,lX,ly,lx,lY,lx,lx],[lY,lY,lx,lY,lX,ly,ly,ly,lx]) vL))) 24745154253376759087581
  ([ly,lX,ly,lx,lY,lx,lx],[ly,ly,lX,ly,lx,lx,lx,lx,lx,lx]) (vN (vN vL 24745154253376759094376 ([ly,lX,ly,lx,lY,lx,lx],[ly,lX,lY,lX,lX,ly,lx,lx,lx,lx]) (vN vL 24745154253376759265876
  ([ly,lX,ly,lx,lY,lx,lx],[ly,lX,lY,lY,lx,ly,lX,ly,lx,lx]) vL)) 24745154253376759276847 ([ly,lX,ly,lx,lY,lx,lx],[lY,lx,ly,lX,lY,lx,ly,ly,lx,lx]) (vN (vN vL 24745154253376759346971
  ([ly,lX,ly,lx,lY,lx,lx],[ly,lx,ly,ly,lx,lY,lX,lY,lx,lx]) vL) 24745154253376759916876 ([ly,lX,ly,lx,lY,lx,lx],[ly,lX,lY,lX,ly,lx,lY,lx,ly,lx]) (vN vL 24775130212496534797638
  ([lY,lX,lY,lx,lY,lx,lx],[lY,lY,lY,lX,ly,lx,ly,lx]) vL)))))) 24775130212496534800638 ([lY,lX,lY,lx,lY,lx,lx],[lY,lY,lY,lx,ly,lX,ly,lx]) (vN (vN (vN (vN (vN vL 24775130212496535321638
  ([lY,lX,lY,lx,lY,lx,lx],[lY,lY,lY,lY,lx,lY,lx,ly,lx]) (vN vL 24775130212496537285013 ([lY,lX,lY,lx,lY,lx,lx],[lY,lY,lY,lx,ly,lX,lX,ly,lx,lx]) vL)) 24775130212496537303253
  ([lY,lX,lY,lx,lY,lx,lx],[lY,lX,lY,lX,lX,ly,ly,ly,lx,lx]) (vN (vN vL 24890422362957219391063 ([lY,lX,ly,lX,lY,lx,lx],[lY,lY,lX,lY,lx,ly,lx]) vL) 24890422362957219391103
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lY,lY,lx,ly,lx]) (vN vL 24890422362957219391727 ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,lY,lY,lX,ly,lx]) vL))) 24890422362957219464563
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lY,lX,lX,lY,lx,lx,lx]) (vN (vN vL 24890422362957219464603 ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lY,lX,lY,lx,lx,lx]) (vN vL 24890422362957219464803
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lX,lY,lY,lx,lx,lx]) vL)) 24890422362957219469178 ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lX,lY,lx,ly,lx,lx]) (vN (vN vL 24890422362957219469602
  ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,lY,lX,lX,ly,lx,lx]) vL) 24890422362957219498238 ([lY,lX,ly,lX,lY,lx,lx],[lY,lY,lY,lx,ly,lX,ly,lx]) (vN vL 24890422362957219498413
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lY,lx,ly,ly,lX,ly,lx]) vL)))) 24890422362957219500913 ([lY,lX,ly,lX,lY,lx,lx],[lY,lY,lx,ly,lX,ly,ly,lx]) (vN (vN (vN vL 24890422362957219855178
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lX,lX,lY,lx,lx,lx,lx]) (vN vL 24890422362957219888853 ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lY,lx,ly,lX,ly,lx,lx]) vL)) 24890422362957219888977
  ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,lY,lX,ly,lX,ly,lx,lx]) (vN (vN vL 24890422362957219889577 ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,ly,lX,lY,lX,ly,lx,lx]) vL) 24890422362957219905077
  ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,ly,lx,lY,lX,lY,lx,lx]) (vN vL 24890422362957221841452 ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,ly,lX,lX,lX,ly,lx,lx,lx]) vL))) 24890422362957221842052
  ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,lX,lX,ly,lX,ly,lx,lx,lx]) (vN (vN vL 24890422362957221985288 ([lY,lX,ly,lX,lY,lx,lx],[lY,lY,lx,ly,lX,ly,lX,ly,lx,lx]) (vN vL 24890422362957221988453
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,ly,ly,lX,lY,lX,ly,lx,lx]) vL)) 24890422362957222063977 ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,lY,lX,ly,ly,lX,lY,lx,lx]) (vN (vN vL 24890422362957222088952
  ([lY,lX,ly,lX,lY,lx,lx],[ly,lX,ly,lX,ly,lx,lY,lY,lx,lx]) vL) 24890422362957222638853 ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lY,lx,ly,lX,lY,lx,ly,lx]) (vN vL 24890422362957222639453
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,ly,lx,lY,lX,lY,lx,ly,lx]) vL))))) 24890422362957222698853 ([lY,lX,ly,lX,lY,lx,lx],[lY,lX,lY,lx,lY,lx,ly,lX,ly,lx]) (vN (vN (vN (vN vL 24890422362957222698973
  ([lY,lX,ly,lX,lY,lx,lx],[lY,lx,lY,lX,lY,lx,ly,lX,ly,lx]) (vN vL 24913480793049356435622 ([lY,lx,lY,lX,lY,lx,lx],[ly,lX,lY,lY,lY,lx,ly,lx]) vL)) 24913480793049356437758
  ([lY,lx,lY,lX,lY,lx,lx],[lY,lY,lY,lx,ly,lX,ly,lx]) (vN (vN vL 24913480793049356960618 ([lY,lx,lY,lX,lY,lx,lx],[lY,lx,lY,lY,lY,lY,lx,ly,lx]) vL) 24913480793049358909133
  ([lY,lx,lY,lX,lY,lx,lx],[lY,lY,lY,lX,lX,ly,lx,ly,lx,lx]) (vN vL 24913480793049359003573 ([lY,lx,lY,lX,lY,lx,lx],[lY,lX,lX,ly,ly,ly,lX,lY,lx,lx]) vL))) 30072804526164996621097
  ([lY,lx,ly,ly,lx,ly,lx],[ly,lX,lY,lX,ly,lx,lx,lx]) (vN (vN vL 30072804526164996621697 ([lY,lx,ly,ly,lx,ly,lx],[ly,lX,ly,lX,lY,lx,lx,lx]) (vN vL 30072804526164997011572
  ([lY,lx,ly,ly,lx,ly,lx],[ly,lX,ly,lx,ly,lx,lx,lx,lx]) vL)) 30072804526164999000052 ([lY,lx,ly,ly,lx,ly,lx],[ly,ly,lX,lY,lY,lX,ly,lx,lx,lx]) (vN (vN vL 30072804526164999001808
  ([lY,lx,ly,ly,lx,ly,lx],[lY,lY,lX,ly,lX,ly,ly,lx,lx,lx]) vL) 30169649932551971767057 ([ly,ly,lx,lY,lx,ly,lx],[lY,lX,ly,lX,ly,lx,lx,lx]) (vN vL 30169649932551971767081
  ([ly,ly,lx,lY,lx,ly,lx],[ly,lX,lY,lX,ly,lx,lx,lx]) vL)))) 30169649932551972157676 ([ly,ly,lx,lY,lx,ly,lx],[ly,lx,ly,lX,ly,lx,lx,lx,lx]) (vN (vN (vN vL 30169649932551974147956
  ([ly,ly,lx,lY,lx,ly,lx],[ly,lX,lY,lY,lX,ly,ly,lx,lx,lx]) (vN vL 30169649932551974166536 ([ly,ly,lx,lY,lx,ly,lx],[ly,ly,lX,ly,lX,lY,lY,lx,lx,lx]) vL)) 30205390499194784023923
  ([lY,lY,lX,lY,lx,ly,lx],[lY,lY,lX,lX,lY,lx,lx,lx]) (vN (vN vL 30205390499194784023963 ([lY,lY,lX,lY,lx,ly,lx],[lY,lX,lY,lX,lY,lx,lx,lx]) vL) 30205390499194784057598
  ([lY,lY,lX,lY,lx,ly,lx],[lY,lY,lY,lx,ly,lX,ly,lx]) (vN vL 30205390499194784422712 ([lY,lY,lX,lY,lx,ly,lx],[ly,lX,lY,lX,lX,lY,lx,lx,lx]) vL))) 30205390499194784423973
  ([lY,lY,lX,lY,lx,ly,lx],[lY,lY,lY,lX,lY,lY,lx,lx,lx]) (vN (vN vL 30205390499194784464048 ([lY,lY,lX,lY,lx,ly,lx],[lY,lY,lX,ly,ly,lX,lY,lx,lx]) (vN vL 30205390499194784602348
  ([lY,lY,lX,lY,lx,ly,lx],[lY,lY,lY,lY,lY,lx,ly,ly,lx]) vL)) 30205390499194786533598 ([lY,lY,lX,lY,lx,ly,lx],[lY,lY,lY,lY,lY,lY,lx,ly,lx,lx]) (vN (vN vL 30205390499194786622958
  ([lY,lY,lX,lY,lx,ly,lx],[lY,lx,lY,lY,lX,ly,lX,lY,lx,lx]) vL) 30205390499194786623337 ([lY,lY,lX,lY,lx,ly,lx],[ly,lX,lY,lX,ly,ly,lX,lY,lx,lx]) (vN vL 30205390499194786651938
  ([lY,lY,lX,lY,lx,ly,lx],[lY,lX,ly,lx,lY,lX,lY,lY,lx,lx]) vL))))))) 30205390499194787258333 ([lY,lY,lX,lY,lx,ly,lx],[lY,lx,lY,lX,lY,lx,ly,lX,ly,lx]) (vN (vN (vN (vN (vN (vN vL
  30205390499194787262973 ([lY,lY,lX,lY,lx,ly,lx],[lY,lY,lY,lY,lx,ly,ly,lX,ly,lx]) (vN vL 30251507359379057903003 ([lY,lX,lY,lY,lx,ly,lx],[lY,lX,lY,lX,lY,lx,lx,lx]) vL))
  30251507359379057903203 ([lY,lX,lY,lY,lx,ly,lx],[lY,lX,lX,lY,lY,lx,lx,lx]) (vN (vN vL 30251507359379057936638 ([lY,lX,lY,lY,lx,ly,lx],[lY,lY,lY,lx,ly,lX,ly,lx]) vL) 30251507359379058298828
  ([lY,lX,lY,lY,lx,ly,lx],[lY,lX,lX,lY,lX,ly,lx,lx,lx]) (vN vL 30251507359379058303213 ([lY,lX,lY,lY,lx,ly,lx],[lY,lY,lX,lY,lY,lY,lx,lx,lx]) vL))) 30251507359379058348728
  ([lY,lX,lY,lY,lx,ly,lx],[lY,lX,ly,ly,lX,lY,lY,lx,lx]) (vN (vN vL 30251507359379058481388 ([lY,lX,lY,lY,lx,ly,lx],[lY,lY,lY,lY,lY,lx,ly,ly,lx]) (vN vL 30251507359379060426853
  ([lY,lX,lY,lY,lx,ly,lx],[lY,lX,ly,ly,lX,lY,lX,ly,lx,lx]) vL)) 30251507359379060490478 ([lY,lX,lY,lY,lx,ly,lx],[lY,lX,ly,lX,lY,lY,lx,lY,lx,lx]) (vN (vN vL 30251507359379060501338
  ([lY,lX,lY,lY,lx,ly,lx],[lY,lY,lX,lY,lx,ly,lX,lY,lx,lx]) vL) 30251507359379060537622 ([lY,lX,lY,lY,lx,ly,lx],[ly,lx,lY,lY,lY,lY,lY,lY,lx,lx]) (vN vL 30251507359379061137253
  ([lY,lX,lY,lY,lx,ly,lx],[lY,lX,lY,lx,lY,lx,ly,lX,ly,lx]) vL)))) 30251507359379061204513 ([lY,lX,lY,lY,lx,ly,lx],[lY,lY,lY,lY,lx,ly,lX,ly,ly,lx]) (vN (vN (vN vL 30970930378253730415401
  ([ly,lX,lY,lY,lX,ly,lx],[ly,lX,lY,lX,ly,lx,lx,lx]) (vN vL 30970930378253730420602 ([ly,lX,lY,lY,lX,ly,lx],[lY,lX,lX,lY,lx,ly,lx,lx]) vL)) 30970930378253730421026
  ([ly,lX,lY,lY,lX,ly,lx],[ly,lX,lY,lX,lX,ly,lx,lx]) (vN (vN vL 30970930378253730421712 ([ly,lX,lY,lY,lX,ly,lx],[lY,lY,lx,ly,ly,ly,lx,lx]) vL) 30970930378253730425256
  ([ly,lX,lY,lY,lX,ly,lx],[ly,ly,ly,lx,lY,lY,lx,lx]) (vN vL 30970930378253730449837 ([ly,lX,lY,lY,lX,ly,lx],[lY,lY,lx,ly,ly,lX,ly,lx]) vL))) 30970930378253730452337
  ([ly,lX,lY,lY,lX,ly,lx],[lY,lY,lx,ly,lX,ly,ly,lx]) (vN (vN vL 30970930378253730452772 ([ly,lX,lY,lY,lX,ly,lx],[lY,lx,lY,lx,ly,ly,ly,lx]) (vN vL 30970930378253730967962
  ([ly,lX,lY,lY,lX,ly,lx],[lY,lY,lx,ly,lX,ly,lx,ly,lx]) vL)) 30970930378253730971112 ([ly,lX,lY,lY,lX,ly,lx],[lY,lY,lX,ly,lX,lY,lx,ly,lx]) (vN (vN vL 30970930378253730972126
  ([ly,lX,lY,lY,lX,ly,lx],[ly,lX,ly,lx,lY,lY,lx,ly,lx]) vL) 30970930378253730972252 ([ly,lX,lY,lY,lX,ly,lx],[lY,lX,ly,lX,lY,lY,lx,ly,lx]) (vN vL 30970930378253730999662
  ([ly,lX,lY,lY,lX,ly,lx],[lY,lY,lY,lx,ly,ly,ly,ly,lx]) vL))))) 30970930378253732936276 ([ly,lX,lY,lY,lX,ly,lx],[ly,lX,lY,lY,lx,ly,lX,ly,lx,lx]) (vN (vN (vN (vN vL 30970930378253732939981
  ([ly,lX,lY,lY,lX,ly,lx],[ly,ly,lX,lY,lX,lY,lX,ly,lx,lx]) (vN vL 30970930378253732940876 ([ly,lX,lY,lY,lX,ly,lx],[ly,lX,ly,lx,lY,lY,lX,ly,lx,lx]) vL)) 30970930378253732950401
  ([ly,lX,lY,lY,lX,ly,lx],[ly,lX,lY,lX,lY,lX,ly,ly,lx,lx]) (vN (vN vL 30970930378253733575372 ([ly,lX,lY,lY,lX,ly,lx],[lY,lx,ly,lX,lY,lX,ly,lx,ly,lx]) vL) 30970930378253733577787
  ([ly,lX,lY,lY,lX,ly,lx],[lY,lY,lY,lx,ly,ly,ly,lx,ly,lx]) (vN vL 30970930378253733587276 ([ly,lX,lY,lY,lX,ly,lx],[ly,lX,lY,lX,ly,lx,lY,lx,ly,lx]) vL))) 30970930378253733597131
  ([ly,lX,lY,lY,lX,ly,lx],[ly,ly,ly,lx,lY,lY,lY,lx,ly,lx]) (vN (vN vL 30970930378253733650252 ([ly,lX,lY,lY,lX,ly,lx],[lY,lX,ly,lx,lY,lx,ly,lX,ly,lx]) (vN vL 30970930378253733650372
  ([ly,lX,lY,lY,lX,ly,lx],[lY,lx,ly,lX,lY,lx,ly,lX,ly,lx]) vL)) 114241838969987860688223 ([lY,lX,ly,lX,ly,lx,lx,lx],[lY,lx,lY,lx,ly,ly,ly,ly,lx]) (vN (vN vL 114269509086098424820851
  ([ly,lX,lY,lX,ly,lx,lx,lx],[ly,lX,lX,ly,lx,lx,lx,lx,lx]) vL) 114269509086098424821876 ([ly,lX,lY,lX,ly,lx,lx,lx],[ly,lX,ly,lx,ly,lx,lx,lx,lx]) (vN vL 114269509086098424821996
  ([ly,lX,lY,lX,ly,lx,lx,lx],[ly,lx,ly,lX,ly,lx,lx,lx,lx]) vL)))) 114269509086098424853751 ([ly,lX,lY,lX,ly,lx,lx,lx],[ly,lX,ly,lx,lY,lx,ly,lx,lx]) (vN (vN (vN vL 114269509086098424856026
  ([ly,lX,lY,lX,ly,lx,lx,lx],[ly,lX,lY,lY,lX,lX,ly,lx,lx]) (vN vL 114269509086098424856271 ([ly,lX,lY,lX,ly,lx,lx,lx],[ly,lx,lY,lx,ly,lX,ly,lx,lx]) vL)) 114269509086098424857226
  ([ly,lX,lY,lX,ly,lx,lx,lx],[ly,lX,lX,lY,lY,lX,ly,lx,lx]) (vN (vN vL 114269509086098425002122 ([ly,lX,lY,lX,ly,lx,lx,lx],[lY,lx,ly,ly,lx,lY,lX,ly,lx]) vL) 114269509086098425003877
  ([ly,lX,lY,lX,ly,lx,lx,lx],[lY,lX,ly,lX,lY,lY,lX,ly,lx]) (vN vL 114945121087798037184937 ([lY,lY,lX,lX,lY,lx,lx,lx],[ly,lX,ly,lX,lY,lX,ly,lx,lx]) vL))) 114945121087798037200048
  ([lY,lY,lX,lX,lY,lx,lx,lx],[lY,lY,lX,ly,ly,lX,lY,lx,lx]) (vN (vN vL 114945121087798037338298 ([lY,lY,lX,lX,lY,lx,lx,lx],[lY,lY,lX,lY,lY,lx,ly,ly,lx]) (vN vL 114961261988862533201247
  ([ly,lX,ly,lX,lY,lx,lx,lx],[lY,lx,lY,lx,ly,ly,ly,ly,lx]) vL)) 114991237947982311034828 ([lY,lX,lY,lX,lY,lx,lx,lx],[lY,lX,lX,lY,lX,ly,lx,lx,lx]) (vN (vN vL 114991237947982311037752
  ([lY,lX,lY,lX,lY,lx,lx,lx],[ly,lX,lY,lX,lX,lY,lx,lx,lx]) vL) 114991237947982311039013 ([lY,lX,lY,lX,lY,lx,lx,lx],[lY,lY,lY,lX,lY,lY,lx,lx,lx]) (vN vL 114991237947982311039213
  ([lY,lX,lY,lX,lY,lx,lx,lx],[lY,lY,lX,lY,lY,lY,lx,lx,lx]) vL)))))) 115221822248903680458577 ([lY,lX,lX,lY,lY,lx,lx,lx],[ly,lX,lY,lX,ly,lX,ly,lx,lx]) (vN (vN (vN (vN (vN vL
  115221822248903680479928 ([lY,lX,lX,lY,lY,lx,lx,lx],[lY,lX,ly,ly,lX,lY,lY,lx,lx]) (vN vL 115221822248903680612538 ([lY,lX,lX,lY,lY,lx,lx,lx],[lY,lY,lX,lY,lY,lx,ly,ly,lx]) vL))
  120265853831558635944778 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lX,lX,lX,lY,lx,lx,lx,lx]) (vN (vN vL 120265853831558635952928 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lX,ly,lX,lX,lY,lx,lx,lx]) vL)
  120265853831558635978013 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lY,lx,ly,lX,lX,ly,lx,lx]) (vN vL 120265853831558635978453 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lX,lY,lx,ly,lX,ly,lx,lx]) vL)))
  120265853831558635978463 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lY,lY,lx,ly,lX,ly,lx,lx]) (vN (vN vL 120265853831558635980663 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lY,lX,lY,lx,ly,ly,lx,lx]) (vN vL
  120265853831558635980713 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lY,lY,lY,lx,ly,ly,lx,lx]) vL)) 120265853831558636109288 ([lY,lX,lX,lY,lx,ly,lx,lx],[lY,lY,lX,ly,lX,lY,lx,ly,lx]) (vN (vN vL
  120754692549511939062602 ([ly,lX,lY,lX,lX,ly,lx,lx],[lY,lX,lX,lX,lY,lx,lx,lx,lx]) vL) 120754692549511939070852 ([ly,lX,lY,lX,lX,ly,lx,lx],[lY,lX,lX,ly,lX,lY,lx,lx,lx]) (vN vL
  120754692549511939112102 ([ly,lX,lY,lX,lX,ly,lx,lx],[lY,lX,lX,ly,ly,lX,lY,lx,lx]) vL)))) 120754692549511939112501 ([ly,lX,lY,lX,lX,ly,lx,lx],[ly,lX,ly,lx,lY,lX,lY,lx,lx]) (vN (vN (vN vL
  120754692549511939117831 ([ly,lX,lY,lX,lX,ly,lx,lx],[ly,ly,lx,lY,lX,lY,lY,lx,lx]) (vN vL 120754692549511939118751 ([ly,lX,lY,lX,lX,ly,lx,lx],[ly,lX,ly,lx,lY,lY,lY,lx,lx]) vL))
  120754692549511939119081 ([ly,lX,lY,lX,lX,ly,lx,lx],[ly,ly,lx,lY,lY,lY,lY,lx,lx]) (vN (vN vL 120754692549511939228252 ([ly,lX,lY,lX,lX,ly,lx,lx],[lY,lX,ly,lX,lY,lY,lx,ly,lx]) vL)
  121545596701672236121358 ([lY,lY,lx,ly,ly,ly,lx,lx],[lY,lx,lx,ly,lX,lX,ly,lx,lx]) (vN vL 121545596701672236122762 ([lY,lY,lx,ly,ly,ly,lx,lx],[ly,lX,lX,lY,lY,lX,ly,lx,lx]) vL)))
  121545596701672236249498 ([lY,lY,lx,ly,ly,ly,lx,lx],[lY,lY,lx,ly,lX,ly,lx,ly,lx]) (vN (vN vL 125631550513998901804302 ([ly,ly,ly,lx,lY,lY,lx,lx],[lY,lx,lx,ly,lX,lX,ly,lx,lx]) (vN vL
  125631550513998901804506 ([ly,ly,ly,lx,lY,lY,lx,lx],[ly,lX,lY,lY,lX,lX,ly,lx,lx]) vL)) 125631550513998901936606 ([ly,ly,ly,lx,lY,lY,lx,lx],[ly,lX,ly,lx,lY,lY,lx,ly,lx]) (vN (vN vL
  150310988241613068139388 ([lY,lY,lY,lX,ly,lx,ly,lx],[lY,lX,lY,lX,lY,lx,lx,lx,lx]) vL) 151307112421593383926652 ([ly,lX,lY,lY,lY,lx,ly,lx],[lY,lX,lY,lX,lY,lx,lx,lx,lx]) (vN vL
  153769752755433609116638 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lX,lY,lx,ly,lX,lY,lx,lx]) vL))))) 153769752755433609116848 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lY,lX,ly,ly,lX,lY,lx,lx]) (vN (vN (vN (vN
  vL 153769752755433609117238 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lX,ly,lx,lY,lX,lY,lx,lx]) (vN vL 153769752755433609122488 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lX,ly,ly,lX,lY,lY,lx,lx]) vL))
  153769752755433609231398 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lY,lY,lY,lx,lY,lx,ly,lx]) (vN (vN vL 153769752755433609231948 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lY,lx,lY,lX,lY,lx,ly,lx]) vL)
  153769752755433609232888 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lX,lY,lx,lY,lY,lx,ly,lx]) (vN vL 153769752755433609233258 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lx,lY,lY,lY,lY,lx,ly,lx]) vL)))
  153769752755433609255148 ([lY,lY,lY,lx,ly,lX,ly,lx],[lY,lY,lY,lY,lY,lx,ly,ly,lx]) (vN (vN vL 153971514018739807287517 ([lY,lY,lx,ly,ly,lX,ly,lx],[ly,ly,lX,lX,ly,lx,lx,lx,lx]) (vN vL
  153971514018739807293392 ([lY,lY,lx,ly,ly,lX,ly,lx],[ly,ly,lX,lY,lX,ly,lx,lx,lx]) vL)) 153971514018739807322767 ([lY,lY,lx,ly,ly,lX,ly,lx],[ly,ly,lX,lY,lY,lX,ly,lx,lx]) (vN (vN vL
  153971514018739807334392 ([lY,lY,lx,ly,ly,lX,ly,lx],[ly,ly,lX,lX,ly,lx,lY,lx,lx]) vL) 153971514018739807338037 ([lY,lY,lx,ly,ly,lX,ly,lx],[ly,lX,ly,lx,lY,lX,lY,lx,lx]) (vN vL
  153971514018739807452648 ([lY,lY,lx,ly,ly,lX,ly,lx],[lY,lY,lX,ly,lX,lY,lx,ly,lx]) vL)))) 153971514018739807469642 ([lY,lY,lx,ly,ly,lX,ly,lx],[ly,ly,lX,lY,lY,lY,lX,ly,lx]) (vN (vN (vN vL
  153971514018739807481198 ([lY,lY,lx,ly,ly,lX,ly,lx],[lY,lY,lY,lx,ly,ly,ly,ly,lx]) (vN vL 156853817780256924727637 ([lY,lY,lx,ly,lX,ly,ly,lx],[ly,lX,lX,ly,ly,lx,lx,lx,lx]) vL))
  156853817780256924733812 ([lY,lY,lx,ly,lX,ly,ly,lx],[ly,lX,lY,lX,ly,ly,lx,lx,lx]) (vN (vN vL 156853817780256924761813 ([lY,lY,lx,ly,lX,ly,ly,lx],[lY,lX,lY,lx,ly,lX,ly,lx,lx]) vL)
  156853817780256924764408 ([lY,lY,lx,ly,lX,ly,ly,lx],[lY,lx,ly,lX,lX,ly,ly,lx,lx]) (vN vL 156853817780256924764687 ([lY,lY,lx,ly,lX,ly,ly,lx],[ly,lX,lY,lY,lX,ly,ly,lx,lx]) vL)))
  156853817780256924893788 ([lY,lY,lx,ly,lX,ly,ly,lx],[lY,lX,ly,lX,lY,lY,lx,ly,lx]) (vN (vN vL 156853817780256924919062 ([lY,lY,lx,ly,lX,ly,ly,lx],[ly,lX,lY,lY,lY,lX,ly,ly,lx]) (vN vL
  156853817780256924921198 ([lY,lY,lx,ly,lX,ly,ly,lx],[lY,lY,lY,lx,ly,ly,ly,ly,lx]) vL)) 157355338634760903168418 ([lY,lx,lY,lx,ly,ly,ly,lx],[lY,lx,lx,ly,ly,ly,lx,lx,lx]) (vN (vN vL
  157355338634760903170102 ([lY,lx,lY,lx,ly,ly,ly,lx],[ly,ly,ly,lx,lx,lY,lx,lx,lx]) vL) 157355338634760903340258 ([lY,lx,lY,lx,ly,ly,ly,lx],[lY,lY,lY,lX,ly,ly,lX,ly,lx]) (vN vL
  157355338634760903355433 ([lY,lx,lY,lx,ly,ly,ly,lx],[lY,lY,lx,lY,lX,ly,ly,ly,lx]) vL))))))))

private lemma x1Cap17_closed : checkClosedCyclicValley 17 x1Cap17BST = true := by decide +kernel

private def x1Pair : WordPair := ([lx,lx,lx,lx,ly,ly,ly], [lx,ly,lx,ly,ly,lx,lY])
private def x1SwapPair : WordPair := ([ly,ly,ly,ly,lx,lx,lx], [ly,lx,ly,lx,lx,ly,lX])
private def x1Block2Pair : WordPair := ([lx,lx,ly,lx,lY,lX,lY], [lx,ly,lX,ly,lx,lY,lY])

private lemma evalPair_x1Pair : evalPair x1Pair = length14CensusX1 := by
  refine pair_ext2 ?_ ?_
  · change (genX * (genX * (genX * (genX * (genY * (genY * (genY * 1))))))) = (length14CensusX1) 0
    dsimp only [length14CensusX1, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]
  · change (genX * (genY * (genX * (genY * (genY * (genX * (genY⁻¹ * 1))))))) = (length14CensusX1) 1
    dsimp only [length14CensusX1, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]

private lemma evalPair_x1SwapPair : evalPair x1SwapPair = applyAut autSwap length14CensusX1 := by
  refine pair_ext2 ?_ ?_
  · change (genY * (genY * (genY * (genY * (genX * (genX * (genX * 1))))))) = (applyAut autSwap length14CensusX1) 0
    dsimp only [applyAut, Function.comp_apply, length14CensusX1, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]
  · change (genY * (genX * (genY * (genX * (genX * (genY * (genX⁻¹ * 1))))))) = (applyAut autSwap length14CensusX1) 1
    dsimp only [applyAut, Function.comp_apply, length14CensusX1, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma evalPair_x1Block2Pair : evalPair x1Block2Pair = length14CensusX1Block2 := by
  refine pair_ext2 ?_ ?_
  · change (genX * (genX * (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * 1))))))) = (length14CensusX1Block2) 0
    dsimp only [length14CensusX1Block2, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]
  · change (genX * (genY * (genX⁻¹ * (genY * (genX * (genY⁻¹ * (genY⁻¹ * 1))))))) = (length14CensusX1Block2) 1
    dsimp only [length14CensusX1Block2, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]

private def x1ToSwapSegs18 : List (List AtomicMove × WordPair) :=
  [
    ([.invSecond, .conjSecondGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .invSecond, .conjSecondGen lX, .conjSecondGen ly, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .invFirst], ([lX,lX,lX,lY,lx,ly,lx,lY],[lx,lx,lx,ly,lx,ly,lX,ly,lx])),
    ([.conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX], ([lY,lX,lX,lX,lY,lx,ly,lx],[lx,lx,ly,lX,ly,lx,lY,lx,ly])),
    ([.conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX], ([lX,lX,lY,lx,ly,lx,lY,lX],[ly,lX,lY,lx,ly,ly,lx,lY,lX,lX,lY,lx,ly,lx,lY])),
    ([.conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .invFirst, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX], ([lx,ly,lX,lY,lX,ly,lx,lY,lx,lx,ly,ly,lx,lY,lX],[lY,lx,lx,ly,ly,lx,lY,lX,lX])),
    ([.conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .invSecond, .invFirst, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .invFirst, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx, .mulFirstBySecond], ([lx,lx,ly,lX,ly,lx,ly,lX,lY,lY,lY,lX,lX],[ly,ly,lX,lY,lY,lY,lX,lX])),
    ([.conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lY, .invSecond, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjFirstGen lY, .mulSecondByFirst, .conjSecondGen ly], ([lx,ly,lX,lY,lY,lX,ly],[lx,ly,ly,ly,lx,lY,lx,ly,lX,lY,lx,ly,lX,lY,lY,lX])),
    ([.conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen lY], ([lx,ly,lX,lY,lY,lX,ly],[lX,ly,lx,lY,lx,ly,ly,lX,lY])),
    ([.invSecond, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjSecondGen ly, .invFirst, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjFirstGen lY], ([lx,lY,lY,lx,ly,ly,lX,ly],[ly,lx,lY,lY,lX,lY,lx,ly,ly])),
    ([.conjFirstGen lX, .conjFirstGen ly, .conjFirstGen ly, .invSecond, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .mulFirstBySecond, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .invFirst, .mulSecondByFirst], ([lX,lY,lx,ly,ly,lx,lY,lY,lX],[lx,ly,ly,lX,lY,lY,lY,lX,ly,lX,lY,lx,ly,ly,lx,lY,lY,lX])),
    ([.conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen ly, .invFirst, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .invSecond, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .mulFirstBySecond], ([lx,lx,ly,ly,lX,lY,lX,ly,lx],[lY,lx,ly,lX,ly,lx])),
    ([.conjFirstGen lX, .invSecond, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjSecondGen lY], ([lY,lx,ly,lX,lY,lX,ly,lx,lx,ly,lX],[lX,lY,lx,lY,lX,ly])),
    ([.mulFirstBySecond, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .invSecond, .conjSecondGen ly, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen lY, .invSecond, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx], ([lx,lx,ly,lX,lX,lY,lY,lX,ly],[lX,lY,lx,ly,lx,lx,lY,lX,lX])),
    ([.conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .invSecond, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .invFirst, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen ly], ([lx,ly,lX,lY,lX,ly,lx],[lY,lx,lY,lX,ly,lx,ly,lX,lX])),
    ([.invSecond, .conjSecondGen lX, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen ly, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen lX, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY], ([ly,lX,lY,lX,ly,lx,lx],[lx,lY,lX,lX,ly,lx,lx,lx,ly,lX,ly])),
    ([.conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .invFirst, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .invSecond, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly], ([lY,lx,ly,lx,lY,lX,lX],[lx,lx,ly,lX,lY,lY,lX,ly,lX,lY])),
    ([.mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .invFirst, .conjFirstGen lX, .conjSecondGen ly, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .invSecond, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY], ([ly,lx,ly,lX,lY,lY,lY,lX],[lX,ly,ly,lx,lx,ly,lX,lY,lY])),
    ([.conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .invFirst, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .mulSecondByFirst, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lY, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly], ([lX,lY,lx,ly,ly,ly,lx,lY],[lx,lx,ly,lX,ly,lx,lY,lX,ly])),
    ([.conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen ly, .conjFirstGen lX, .mulSecondByFirst, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .invFirst, .conjFirstGen lx, .conjFirstGen lY, .mulSecondByFirst, .conjSecondGen ly, .conjSecondGen lX], ([lx,ly,lX,lY,lY,lY,lX,ly],[ly,ly,ly,ly,lx,ly,lx,lx,ly,lX,lY,lY,lY])),
    ([.conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lY, .invSecond, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lY, .invFirst, .conjFirstGen lX, .conjFirstGen lX, .invSecond, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX], ([ly,ly,ly,ly,lx,lx,lx],[lx,ly,lX,ly,lx,ly,lx])),
    ([.conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx], ([ly,ly,ly,ly,lx,lx,lx],[ly,lx,ly,lx,lx,ly,lX]))
  ]

private def x1ToBlock2Segs18 : List (List AtomicMove × WordPair) :=
  [
    ([.invSecond, .conjSecondGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .invSecond, .conjSecondGen lX, .conjSecondGen ly, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .invFirst], ([lX,lX,lX,lY,lx,ly,lx,lY],[lx,lx,lx,ly,lx,ly,lX,ly,lx])),
    ([.conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX], ([lY,lX,lX,lX,lY,lx,ly,lx],[lx,lx,ly,lX,ly,lx,lY,lx,ly])),
    ([.conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX], ([lX,lX,lY,lx,ly,lx,lY,lX],[ly,lX,lY,lx,ly,ly,lx,lY,lX,lX,lY,lx,ly,lx,lY])),
    ([.conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .invFirst, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX], ([lx,ly,lX,lY,lX,ly,lx,lY,lx,lx,ly,ly,lx,lY,lX],[lY,lx,lx,ly,ly,lx,lY,lX,lX])),
    ([.conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .invSecond, .invFirst, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .invFirst, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx, .mulFirstBySecond], ([lx,lx,ly,lX,ly,lx,ly,lX,lY,lY,lY,lX,lX],[ly,ly,lX,lY,lY,lY,lX,lX])),
    ([.conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lY, .invSecond, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjFirstGen lY, .mulSecondByFirst, .conjSecondGen ly], ([lx,ly,lX,lY,lY,lX,ly],[lx,ly,ly,ly,lx,lY,lx,ly,lX,lY,lx,ly,lX,lY,lY,lX])),
    ([.conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen lY], ([lx,ly,lX,lY,lY,lX,ly],[lX,ly,lx,lY,lx,ly,ly,lX,lY])),
    ([.invSecond, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjSecondGen ly, .invFirst, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjFirstGen lY], ([lx,lY,lY,lx,ly,ly,lX,ly],[ly,lx,lY,lY,lX,lY,lx,ly,ly])),
    ([.conjFirstGen lX, .conjFirstGen ly, .conjFirstGen ly, .invSecond, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .mulFirstBySecond, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .invFirst, .mulSecondByFirst], ([lX,lY,lx,ly,ly,lx,lY,lY,lX],[lx,ly,ly,lX,lY,lY,lY,lX,ly,lX,lY,lx,ly,ly,lx,lY,lY,lX])),
    ([.conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen ly, .invFirst, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .invSecond, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .mulFirstBySecond], ([lx,lx,ly,ly,lX,lY,lX,ly,lx],[lY,lx,ly,lX,ly,lx])),
    ([.conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .invSecond, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lY], ([ly,lX,lX,ly,lx,lx,lx,ly,lX,lY,lx],[ly,lX,lY,lx,lY,lX])),
    ([.conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjSecondGen lY, .mulFirstBySecond, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .invSecond, .conjSecondGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX], ([ly,lx,lx,lx,ly,lX,lX,lY,lX],[ly,lX,ly,lx,lx,lx,lx,ly,lX,lX,lY])),
    ([.conjSecondGen lY, .conjFirstGen lY, .invSecond, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lx, .conjSecondGen lx, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .invSecond, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX], ([lY,lx,lx,lY,lX,ly,lX,lX],[lx,lx,lx,ly,lX,lY,lX,ly,lX])),
    ([.conjSecondGen lX, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lX, .invFirst, .conjSecondGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .invFirst, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lX, .conjSecondGen ly, .mulFirstBySecond, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx, .invSecond], ([ly,lX,lY,lY,lx,lx,lY,lX,ly,lX],[ly,lx,lY,lY,lx,ly,lX])),
    ([.conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .mulFirstBySecond, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen ly, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly], ([lx,lY,lx,ly,lx,lY,lX,ly,lX,lY],[ly,lx,lY,lY,lx,ly,lX])),
    ([.conjFirstGen lX, .conjFirstGen ly, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen lX, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen ly, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen ly], ([lx,lx,ly,lx,lY,lX,lY],[lx,ly,lX,ly,lx,lY,lY]))
  ]

private lemma x1ToSwap_segs18_ok :
    checkAtomicCyclicSegments 18 x1Pair x1ToSwapSegs18 x1SwapPair = true := by decide +kernel

private lemma x1ToBlock2_segs18_ok :
    checkAtomicCyclicSegments 18 x1Pair x1ToBlock2Segs18 x1Block2Pair = true := by decide +kernel

/-- **Exact Minimal Cyclic-Peak Theorem (`= 18`) for `X1 ↔ applyAut autSwap X1`**. -/
theorem exact_minimal_cyclicPeak_length14CensusX1_autSwap :
    ¬ ACEquivBoundedCyclic 17 length14CensusX1 (applyAut autSwap length14CensusX1) ∧
    ACEquivBoundedCyclic 18 length14CensusX1 (applyAut autSwap length14CensusX1) := by
  refine ⟨?_, ?_⟩
  · exact not_acEquivBoundedCyclic_of_valleyCert x1Cap17_closed
      (congrFun evalPair_x1Pair 0) (congrFun evalPair_x1Pair 1) (by decide +kernel)
      (congrFun evalPair_x1SwapPair 0) (congrFun evalPair_x1SwapPair 1) (by decide +kernel)
  · have h := acEquivBoundedCyclic_of_checkAtomicCyclicSegments 18 _ _ _ x1ToSwap_segs18_ok
    rwa [evalPair_x1Pair, evalPair_x1SwapPair] at h

/-- **Exact Minimal Cyclic-Peak Theorem (`= 18`) for Cross-Block Census Collapse `X1 ↔ X1Block2`**. -/
theorem exact_minimal_cyclicPeak_length14CensusX1_block2 :
    ¬ ACEquivBoundedCyclic 17 length14CensusX1 length14CensusX1Block2 ∧
    ACEquivBoundedCyclic 18 length14CensusX1 length14CensusX1Block2 := by
  refine ⟨?_, ?_⟩
  · exact not_acEquivBoundedCyclic_of_valleyCert x1Cap17_closed
      (congrFun evalPair_x1Pair 0) (congrFun evalPair_x1Pair 1) (by decide +kernel)
      (congrFun evalPair_x1Block2Pair 0) (congrFun evalPair_x1Block2Pair 1) (by decide +kernel)
  · have h := acEquivBoundedCyclic_of_checkAtomicCyclicSegments 18 _ _ _ x1ToBlock2_segs18_ok
    rwa [evalPair_x1Pair, evalPair_x1Block2Pair] at h

theorem not_acEquivBoundedCyclic_17_length14CensusX1_trivial :
    ¬ ACEquivBoundedCyclic 17 length14CensusX1 (trivialPresentation 2) :=
  not_acEquivBoundedCyclic_of_valleyCert (q0 := [lx]) (q1 := [ly]) x1Cap17_closed
    (congrFun evalPair_x1Pair 0) (congrFun evalPair_x1Pair 1) (by decide +kernel)
    eval_lx_triv0 eval_ly_triv1 (by decide +kernel)


end TruthMines.AndrewsCurtisConjecture
