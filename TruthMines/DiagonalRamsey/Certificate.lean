module

public import TruthMines.DiagonalRamsey.RectWitnesses

/-!
# An upper bound for diagonal Ramsey numbers

See the [mathematical guide](README.md) for the argument and its relation
to [Erdős problem 77](https://www.erdosproblems.com/77).
-/

@[expose] public section

namespace TruthMines.DiagonalRamsey

open Cert Twin Real

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem parameters : Verified menu := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  let P : Profile := ⟨0.28, 0.820173149, 0.463936364, 0.493534787, 0.010245403⟩
  have hp : P.check := by decide +kernel
  exact ⟨P, Profile.check_sound hp, by norm_num [P, val, scale], by norm_num [P, val, scale]⟩

/-- For every sufficiently large `k`, every graph on at least the floor of
this exponential has a clique or an independent set of order `k`. -/
theorem diagonal_ramsey : EventualUpper (25 / 8) := by
  apply Twin.finish (covered parameters).close (RectCheck.diagonal_ceiling parameters) (val_nn _) (by norm_num)
  exact diagonal_log (by decide +kernel) (by decide) (by decide)

end TruthMines.DiagonalRamsey
