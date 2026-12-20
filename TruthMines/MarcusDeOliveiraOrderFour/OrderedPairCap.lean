import TruthMines.MarcusDeOliveiraOrderFour.WeakGap

namespace TruthMines.MarcusDeOliveiraOrderFour

/-- A pair of length-`u` and length-`v` vectors gives an exact one-square estimate. -/
theorem pair_mass_square_bound
    {u v a c x z : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : x ^ 2 + a ^ 2 = u ^ 2) (hc : z ^ 2 + c ^ 2 = v ^ 2) :
    (v / u * a ^ 2 + u / v * c ^ 2) / 2 ≤ u * v + x * z := by
  have hid : u * v + x * z - (v / u * a ^ 2 + u / v * c ^ 2) / 2 =
      (v * x + u * z) ^ 2 / (2 * u * v) := by
    field_simp [ne_of_gt hu, ne_of_gt hv]
    nlinarith [congrArg (fun t : ℝ => v ^ 2 * t) ha,
      congrArg (fun t : ℝ => u ^ 2 * t) hc]
  apply sub_nonneg.mp
  rw [hid]
  positivity

/-- With ordered, interior pair masses, all possible gain comes from just one pair. -/
theorem ordered_pair_energy
    {u v a b c e x y z t h : ℝ} (hv : 0 < v) (hu : u < 1)
    (hvu : v ≤ u) (hn : 0 ≤ u + v - 1)
    (ha : x ^ 2 + a ^ 2 = u ^ 2) (hb : y ^ 2 + b ^ 2 = (1-u) ^ 2)
    (hc : z ^ 2 + c ^ 2 = v ^ 2) (he : t ^ 2 + e ^ 2 = (1-v) ^ 2)
    (hh : 2*h = a*b + c*e - u*v - (1-u)*(1-v) - x*z - y*t) :
    2*h ≤ (u+v-1)/2 * (e^2/(1-v) - c^2/v) := by
  have hu0 : 0 < u := lt_of_lt_of_le hv hvu
  have hv1 : v < 1 := lt_of_le_of_lt hvu hu
  have hu' : 0 < 1-u := sub_pos.mpr hu
  have hv' : 0 < 1-v := sub_pos.mpr hv1
  have hp := pair_mass_square_bound hu0 hv ha hc
  have hq := pair_mass_square_bound hu' hv' hb he
  have hrat : u/v ≤ (1-v)/(1-u) := (div_le_div_iff₀ hv hu').2
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hvu) hn])
  have hsq : 0 ≤ (v*a-u*b)^2/(u*v) := by positivity
  have heq : (v*a-u*b)^2/(u*v) = (v/u)*a^2+(u/v)*b^2-2*a*b := by
    field_simp [ne_of_gt hu0, ne_of_gt hv]
    ring
  rw [heq] at hsq
  have hfirst : 2*a*b ≤ (v/u)*a^2+((1-v)/(1-u))*b^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrat) (sq_nonneg b)]
  have hid : c*e-((u/v)*c^2+((1-u)/(1-v))*e^2)/2 =
      -((1-v)*c-v*e)^2/(2*v*(1-v)) +
        (u+v-1)/2*(e^2/(1-v)-c^2/v) := by
    field_simp [ne_of_gt hv, ne_of_gt hv']
    ring
  have hpos : 0 ≤ ((1-v)*c-v*e)^2/(2*v*(1-v)) := by positivity
  calc
    2*h ≤ c*e-((u/v)*c^2+((1-u)/(1-v))*e^2)/2 := by
      linarith only [hh, hp, hq, hfirst]
    _ = -(((1-v)*c-v*e)^2/(2*v*(1-v))) +
        (u+v-1)/2*(e^2/(1-v)-c^2/v) := by rw [hid]; ring
    _ ≤ _ := by linarith only [hpos]

private theorem pair_sq_diff_le {c e v : ℝ} (hc : |c| ≤ v) (he : |e| ≤ 1-v) :
    e^2-c^2 ≤ |e-c| := by
  calc
    e^2-c^2 = (e+c)*(e-c) := by ring
    _ ≤ |(e+c)*(e-c)| := le_abs_self _
    _ = abs (e+c) * abs (e-c) := abs_mul _ _
    _ ≤ (abs e + abs c) * abs (e-c) := mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    _ ≤ 1 * abs (e-c) := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = _ := one_mul _

/-- The ordered opposite-sign branch: the center is bounded by the signed weak gap. -/
theorem ordered_opposite_weak_cap
    {u v a b c e x y z t h : ℝ} (hv : 0 < v) (hu : u < 1)
    (hvu : v ≤ u) (hn : 0 ≤ u + v - 1) (hside : v ≤ 1/2)
    (ha : x ^ 2 + a ^ 2 = u ^ 2) (hb : y ^ 2 + b ^ 2 = (1-u) ^ 2)
    (hc : z ^ 2 + c ^ 2 = v ^ 2) (he : t ^ 2 + e ^ 2 = (1-v) ^ 2)
    (hh : 2*h = a*b + c*e - u*v - (1-u)*(1-v) - x*z - y*t)
    (hca : |c| ≤ v) (hea : |e| ≤ 1-v) : h ≤ (u+v-1)*|e-c|/2 := by
  have hmain := ordered_pair_energy hv hu hvu hn ha hb hc he hh
  have hv' : 0 < 1-v := by linarith
  have hc' : c^2/(1-v) ≤ c^2/v :=
    div_le_div_of_nonneg_left (sq_nonneg c) hv (by linarith)
  have hdiff := pair_sq_diff_le hca hea
  have hdiv : (e^2-c^2)/(1-v) ≤ 2*|e-c| := (div_le_iff₀ hv').2 (by
    nlinarith [mul_nonneg (abs_nonneg (e-c)) (show 0 ≤ 1-2*v by linarith)])
  rw [sub_div] at hdiv
  have hbr : e^2/(1-v)-c^2/v ≤ 2*|e-c| := by linarith
  have hs := mul_le_mul_of_nonneg_left hbr (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2))
  linarith

end TruthMines.MarcusDeOliveiraOrderFour
