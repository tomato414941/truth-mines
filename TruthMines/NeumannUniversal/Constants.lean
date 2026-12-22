import TruthMines.NeumannUniversal.Certificate

/-!
# Exact certificates in dimensions two to six

Positivity is checked in Bernstein form on rational subintervals. All data are rational.
-/

open MeasureTheory

noncomputable section
namespace TruthMines.NeumannUniversal

/-- Bernstein positivity in degree three. -/
lemma bernstein_three {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b c d : NNReal) :
    0 ≤ a * v ^ 3 + b * (u * v ^ 2) + c * (u ^ 2 * v) + d * u ^ 3 := by positivity

/-- Bernstein positivity in degree five. -/
lemma bernstein_five {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b c d e f : NNReal) :
    0 ≤ a * v ^ 5 + b * (u * v ^ 4) + c * (u ^ 2 * v ^ 3) + d * (u ^ 3 * v ^ 2) +
      e * (u ^ 4 * v) + f * u ^ 5 := by positivity

theorem admissible_two : Admissible 2 (1/34) (1/4) (3/25) (27/20) where
  nu := by norm_num
  theta := by norm_num
  alpha := by norm_num
  rho := by norm_num
  room := by norm_num
  inner t ha hb := by
    replace hb : t ≤ 729/400 := hb.trans (by norm_num)
    rcases le_total t (1/2) with hb | ha
    · have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (59103491/1062500) (1269629106112919/8500000000000) (318065974490719/2125000000000)
        (293184803685557/4250000000000) (32750108326319/2125000000000)
        (15931945784119/8500000000000)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack, divg]; push_cast; ring
    rcases le_total t (15/16) with hb | ha
    · have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (254911132545904/69755615234375) (555785801343986/69755615234375)
        (2389701696809104/69755615234375) (4884610710349936/69755615234375)
        (3922623307793984/69755615234375) (218537455247264/13951123046875)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack, divg]; push_cast; ring
    have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (6829295476477/14766761395845) (6703344619133911/1845845174480625)
      (29861672287400/2953352279169) (35324581596200/2953352279169)
      (21388362880000/2953352279169) (5120000000000/2953352279169)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack, divg]; push_cast; ring
  low t ha hb := by
    rcases le_total t (1/2) with hb | ha
    · have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (128/17) (641584797/68000000) (118966197/34000000) (41027597/68000000)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack]; push_cast; ring
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (41027597/68000000) (2058297/17000000) (36437277/13600000) (73830397/34000000)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring
  high t ha hb := by
    replace hb : t ≤ 729/400 := hb.trans (by norm_num)
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (295321588/605391913) (217986577149/60539191300) (3072000000/605391913)
      (1024000000/605391913)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring

theorem value_two : (11/20) ≤ value 2 (1/34) (1/4) (3/25) (27/20) := by
  have h1 := integral_poly (fun i =>
    ([0, 59103491/34000000, 0, -1192650547/272000000, 0, 69608907/16000000, 0, -39483/20000, 0,
      27/100] : List ℝ).getD i 0) 10 0 1
  have h2 := integral_poly (fun i =>
    ([0, 0, 0, 43211719081593/8000000000000, 0, -138052254788793/8000000000000, 0,
      108061618617/5000000000, 0, -333161019/25000000, 0, 126837/31250, 0, -306/625] : List ℝ).getD i 0) 14 1 (27/20)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  rw [value]
  have e1 : ∫ y in (0 : ℝ)..1, y ^ (2 - 1) * ((slack 2 (1/34) (1/4) (3/25) (27/20) (y ^ 2) +
      divg 2 (3/25) (27/20) (y ^ 2)) * (1 - y ^ 2)) = (60559571/217600000) := by
    refine Eq.trans ?_ (h1.trans (by norm_num))
    congr 1
    funext y
    simp only [slack, divg]; push_cast; ring
  have e2 : ∫ y in (1 : ℝ)..(27/20), y ^ (2 - 1) * (((3/25) * ((27/20) ^ 2 - y ^ 2) ^ 2) ^ 2 *
      y ^ 2 / (1/34) * (1 - y ^ 2)) = (-15975060701730440037/5120000000000000000000) := by
    refine Eq.trans ?_ (h2.trans (by norm_num))
    congr 1
    funext y
    ring
  rw [e1, e2]
  norm_num

theorem admissible_three : Admissible 3 (1/38) (3/10) (1/8) (4/3) where
  nu := by norm_num
  theta := by norm_num
  alpha := by norm_num
  rho := by norm_num
  room := by norm_num
  inner t ha hb := by
    replace hb : t ≤ 16/9 := hb.trans (by norm_num)
    rcases le_total t (7/8) with hb | ha
    · have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (35405824/8621991) (53148286976/10475719065) (20747611712/10475719065)
        (5181503932/3491906355) (3379691416/2095143813) (36808883105/67044602016)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack, divg]; push_cast; ring
    have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (66255989589/141091340000) (14757077716/4409104375) (40417443828/4409104375)
      (46301502528/4409104375) (27960754176/4409104375) (6772211712/4409104375)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack, divg]; push_cast; ring
  low t ha hb := by
    rcases le_total t (1/2) with hb | ha
    · have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (140/19) (231836/23085) (110008/23085) (419921/369360)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack]; push_cast; ring
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (419921/369360) (379699/184680) (426979/92340) (127001/46170)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring
  high t ha hb := by
    replace hb : t ≤ 16/9 := hb.trans (by norm_num)
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (54429/74480) (40577/9310) (10935/1862) (3645/1862)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring

theorem value_three : (23/50) ≤ value 3 (1/38) (3/10) (1/8) (4/3) := by
  have h1 := integral_poly (fun i =>
    ([0, 0, 2161/1026, 0, -80599/15390, 0, 16291/3240, 0, -1573/720, 0, 23/80] : List ℝ).getD i 0) 11 0 1
  have h2 := integral_poly (fun i =>
    ([0, 0, 0, 0, 38912/6561, 0, -126464/6561, 0, 17936/729, 0, -418/27, 0, 1387/288, 0, -19/32] : List ℝ).getD i 0) 15 1 (4/3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  rw [value]
  have e1 : ∫ y in (0 : ℝ)..1, y ^ (3 - 1) * ((slack 3 (1/38) (3/10) (1/8) (4/3) (y ^ 2) +
      divg 3 (1/8) (4/3) (y ^ 2)) * (1 - y ^ 2)) = (3705503/23700600) := by
    refine Eq.trans ?_ (h1.trans (by norm_num))
    congr 1
    funext y
    simp only [slack, divg]; push_cast; ring
  have e2 : ∫ y in (1 : ℝ)..(4/3), y ^ (3 - 1) * (((1/8) * ((4/3) ^ 2 - y ^ 2) ^ 2) ^ 2 *
      y ^ 2 / (1/38) * (1 - y ^ 2)) = (-558725761/188028077328) := by
    refine Eq.trans ?_ (h2.trans (by norm_num))
    congr 1
    funext y
    ring
  rw [e1, e2]
  norm_num

theorem admissible_four : Admissible 4 (1/40) (2/5) (3/20) (13/10) where
  nu := by norm_num
  theta := by norm_num
  alpha := by norm_num
  rho := by norm_num
  room := by norm_num
  inner t ha hb := by
    replace hb : t ≤ 169/100 := hb.trans (by norm_num)
    rcases le_total t (7/8) with hb | ha
    · have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (780288/153125) (28187420088/4689453125) (12339667152/4689453125)
        (10187173428/4689453125) (9229863252/4689453125) (5741498151/9378906250)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack, divg]; push_cast; ring
    have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (200952435285/230127234086) (3347098227519/575318085215) (1732892846400/115063617043)
      (1947940963200/115063617043) (1175548800000/115063617043) (288000000000/115063617043)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack, divg]; push_cast; ring
  low t ha hb := by
    rcases le_total t (1/2) with hb | ha
    · have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (36/5) (4887873/500000) (1237023/250000) (668673/500000)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack]; push_cast; ring
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (668673/500000) (192249/62500) (603153/100000) (814473/250000)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring
  high t ha hb := by
    replace hb : t ≤ 169/100 := hb.trans (by norm_num)
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (90497/73002) (3868469/608350) (100000/12167) (100000/36501)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring

theorem value_four : (2/5) ≤ value 4 (1/40) (2/5) (3/20) (13/10) := by
  have h1 := integral_poly (fun i =>
    ([0, 0, 0, 130683/50000, 0, -417741/62500, 0, 1621749/250000, 0, -3471/1250, 0, 9/25] : List ℝ).getD i 0) 12 0 1
  have h2 := integral_poly (fun i =>
    ([0, 0, 0, 0, 0, 7341576489/1000000000, 0, -24718088889/1000000000, 0, 81998631/2500000, 0,
      -1075347/50000, 0, 873/125, 0, -9/10] : List ℝ).getD i 0) 16 1 (13/10)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  rw [value]
  have e1 : ∫ y in (0 : ℝ)..1, y ^ (4 - 1) * ((slack 4 (1/40) (2/5) (3/20) (13/10) (y ^ 2) +
      divg 4 (3/20) (13/10) (y ^ 2)) * (1 - y ^ 2)) = (205267/2000000) := by
    refine Eq.trans ?_ (h1.trans (by norm_num))
    congr 1
    funext y
    simp only [slack, divg]; push_cast; ring
  have e2 : ∫ y in (1 : ℝ)..(13/10), y ^ (4 - 1) * (((3/20) * ((13/10) ^ 2 - y ^ 2) ^ 2) ^ 2 *
      y ^ 2 / (1/40) * (1 - y ^ 2)) = (-131017937970324969/56000000000000000000) := by
    refine Eq.trans ?_ (h2.trans (by norm_num))
    congr 1
    funext y
    ring
  rw [e1, e2]
  norm_num

theorem admissible_five : Admissible 5 (1/44) (2/5) (9/50) (9/7) where
  nu := by norm_num
  theta := by norm_num
  alpha := by norm_num
  rho := by norm_num
  room := by norm_num
  inner t ha hb := by
    replace hb : t ≤ 81/49 := hb.trans (by norm_num)
    rcases le_total t (3/8) with hb | ha
    · have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (4825833472/10696455) (4645774844452864/3210273556875) (5853228846586112/3210273556875)
        (3625119892764416/3210273556875) (1112583269846368/3210273556875)
        (138694084016519/3210273556875)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack, divg]; push_cast; ring
    rcases le_total t (13/16) with hb | ha
    · have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (13314632065585824/666111946548125) (19632521154386544/666111946548125)
        (18782844024788112/666111946548125) (31084265407628856/666111946548125)
        (28059280276488018/666111946548125) (8490360613847547/666111946548125)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack, divg]; push_cast; ring
    have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (416027670078529803/854475815925180625) (3435091567595800944/854475815925180625)
      (2051701350146133504/170895163185036125) (2240770154656782336/170895163185036125)
      (279499907612147712/34179032637007225) (2887918475280384/1367161305480289)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack, divg]; push_cast; ring
  low t ha hb := by
    rcases le_total t (1/2) with hb | ha
    · have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (78/11) (25411059/3301375) (7705107/3301375) (6413961/13205500)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack]; push_cast; ring
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (6413961/13205500) (3831669/6602750) (13832514/3301375) (9419862/3301375)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring
  high t ha hb := by
    replace hb : t ≤ 81/49 := hb.trans (by norm_num)
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (230786619/180224000) (1300007601/180224000) (13764933/1441792) (4588311/1441792)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring

theorem value_five : (37/100) ≤ value 5 (1/44) (2/5) (9/50) (9/7) := by
  have h1 := integral_poly (fun i =>
    ([0, 0, 0, 0, 1767273/528220, 0, -114781101/13205500, 0, 5038767/600250, 0, -42633/12250, 0,
      54/125] : List ℝ).getD i 0) 13 0 1
  have h2 := integral_poly (fun i =>
    ([0, 0, 0, 0, 0, 0, 38354628411/3603000625, 0, -131163358887/3603000625, 0,
      3612735918/73530625, 0, -49220622/1500625, 0, 332343/30625, 0, -891/625] : List ℝ).getD i 0) 17 1 (9/7)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  rw [value]
  have e1 : ∫ y in (0 : ℝ)..1, y ^ (5 - 1) * ((slack 5 (1/44) (2/5) (9/50) (9/7) (y ^ 2) +
      divg 5 (9/50) (9/7) (y ^ 2)) * (1 - y ^ 2)) = (46266483/600850250) := by
    refine Eq.trans ?_ (h1.trans (by norm_num))
    congr 1
    funext y
    simp only [slack, divg]; push_cast; ring
  have e2 : ∫ y in (1 : ℝ)..(9/7), y ^ (5 - 1) * (((9/50) * ((9/7) ^ 2 - y ^ 2) ^ 2) ^ 2 *
      y ^ 2 / (1/44) * (1 - y ^ 2)) = (-460816531769055744/160660448722414834375) := by
    refine Eq.trans ?_ (h2.trans (by norm_num))
    congr 1
    funext y
    ring
  rw [e1, e2]
  norm_num

theorem admissible_six : Admissible 6 (1/52) (9/20) (41/200) (5/4) where
  nu := by norm_num
  theta := by norm_num
  alpha := by norm_num
  rho := by norm_num
  room := by norm_num
  inner t ha hb := by
    replace hb : t ≤ 25/16 := hb.trans (by norm_num)
    rcases le_total t (3/4) with hb | ha
    · have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (51751/3159) (267464837/12939264) (104841101/16174080) (1164910459/808704000)
        (977879389/404352000) (7973462053/8087040000)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack, divg]; push_cast; ring
    have h := bernstein_five (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (7973462053/12067022500) (49495607699/9653618000) (9159018192/603351125)
      (376048024/24134045) (46102528/4826809) (12058624/4826809)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack, divg]; push_cast; ring
  low t ha hb := by
    rcases le_total t (1/2) with hb | ha
    · have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
        (92/13) (1886567/239616) (1835819/599040) (26969563/29952000)
      refine sub_nonneg.mp (h.trans_eq ?_)
      simp only [slack]; push_cast; ring
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (26969563/29952000) (17506607/7488000) (21365759/3328000) (6014803/1664000)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring
  high t ha hb := by
    replace hb : t ≤ 25/16 := hb.trans (by norm_num)
    have h := bernstein_three (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (6014803/2369250) (30268637/2527200) (47104/3159) (47104/9477)
    refine sub_nonneg.mp (h.trans_eq ?_)
    simp only [slack]; push_cast; ring

theorem value_six : (1/3) ≤ value 6 (1/52) (9/20) (41/200) (5/4) := by
  have h1 := integral_poly (fun i =>
    ([0, 0, 0, 0, 0, 51751/13312, 0, -1090385/106496, 0, 408401/40960, 0, -131897/32000, 0,
      2009/4000] : List ℝ).getD i 0) 14 0 1
  have h2 := integral_poly (fun i =>
    ([0, 0, 0, 0, 0, 0, 0, 13658125/1048576, 0, -48622925/1048576, 0, 1070797/16384, 0,
      -2338271/51200, 0, 633737/40000, 0, -21853/10000] : List ℝ).getD i 0) 18 1 (5/4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  rw [value]
  have e1 : ∫ y in (0 : ℝ)..1, y ^ (6 - 1) * ((slack 6 (1/52) (9/20) (41/200) (5/4) (y ^ 2) +
      divg 6 (41/200) (5/4) (y ^ 2)) * (1 - y ^ 2)) = (18385733/319488000) := by
    refine Eq.trans ?_ (h1.trans (by norm_num))
    congr 1
    funext y
    simp only [slack, divg]; push_cast; ring
  have e2 : ∫ y in (1 : ℝ)..(5/4), y ^ (6 - 1) * (((41/200) * ((5/4) ^ 2 - y ^ 2) ^ 2) ^ 2 *
      y ^ 2 / (1/52) * (1 - y ^ 2)) = (-35347866853221/19241453486080000) := by
    refine Eq.trans ?_ (h2.trans (by norm_num))
    congr 1
    funext y
    ring
  rw [e1, e2]
  norm_num

end TruthMines.NeumannUniversal
