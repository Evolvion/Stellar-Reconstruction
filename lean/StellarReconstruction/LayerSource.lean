import StellarReconstruction.Layer

/-! Section VII. Pointwise control of the source after the principal
exponential has been factored out. No lower bound on g is used. -/

noncomputable section
namespace StellarReconstruction.LayerSource

open Layer Set Real

variable {g K L y w : ℝ → ℝ} {ν b d C A : ℝ}

theorem exponential_error {x B : ℝ} (hb : 1 ≤ B) (he : exp x ≤ B) :
    |exp x - 1| ≤ B * |x| := by
  apply abs_le.mpr
  constructor
  · have hi := Real.add_one_le_exp x
    linarith [le_abs_self (-x), neg_le_abs x, mul_le_mul_of_nonneg_right hb (abs_nonneg x)]
  · have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hi
    nlinarith only [hi, mul_le_mul_of_nonneg_left (le_abs_self x) (exp_pos x).le,
      mul_le_mul_of_nonneg_right he (abs_nonneg x)]

theorem cumulative_bounds (h : LayerData g K L b d C) {z : ℝ} (hz : z ∈ Icc 0 b) :
    0 ≤ cumulative g z ∧ cumulative g z ≤ C * b := by
  have sub : uIcc 0 z ⊆ Icc 0 b := by
    rw [uIcc_of_le hz.1]
    exact Icc_subset_Icc_right hz.2
  have hi := (h.cont.mono sub).intervalIntegrable (μ := MeasureTheory.volume)
  refine ⟨intervalIntegral.integral_nonneg hz.1
    (fun x hx => h.nonneg x ⟨hx.1, hx.2.trans hz.2⟩), ?_⟩
  have hu := intervalIntegral.integral_mono_on hz.1 hi
    (intervalIntegrable_const (c := C)) (fun x hx => h.profile x ⟨hx.1, hx.2.trans hz.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hz.2 h.const_pos.le)

def ceiling (A C b : ℝ) := exp (A * (1 + C * b))

def errorFactor (A C b : ℝ) := ceiling A C b * (4 * A + C + A * C)

theorem ceiling_bounds (h : LayerData g K L b d C) (ha : 1 ≤ A) (hn : A ≤ ν)
    {z e : ℝ} (hz : z ∈ Icc 0 b) (he : |e| ≤ A * (1 / ν + cumulative g z)) :
    1 ≤ ceiling A C b ∧ exp e ≤ ceiling A C b := by
  have ht := h.length
  have hc := h.const_pos
  have hp := zero_lt_one.trans_le ha
  have hv := hp.trans_le hn
  refine ⟨one_le_exp_iff.mpr (by positivity), exp_le_exp.mpr ?_⟩
  exact (le_abs_self e).trans (he.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((div_le_one hv).mpr (ha.trans hn)) (cumulative_bounds h hz).2) hp.le))

theorem source_bound (h : LayerData g K L b d C) (ha : 1 ≤ A) (hn : A ≤ ν)
    {z : ℝ} (hz : z ∈ Icc 0 b) (hw : |w z - ν| ≤ A)
    (he : |exponent K y w ν z| ≤ A * (1 / ν + cumulative g z)) :
    |source K L y w ν z - 2 * ν * g z| ≤
      errorFactor A C b * (g z + 2 * ν * cumulative g z) := by
  let e := exponent K y w ν z
  let B := ceiling A C b
  let J := cumulative g z
  have hc := h.const_pos
  have hp := zero_lt_one.trans_le ha
  have hv := hp.trans_le hn
  have hJ : 0 ≤ J := (cumulative_bounds h hz).1
  have hg := h.nonneg z hz
  obtain ⟨hb, hE⟩ := ceiling_bounds h ha hn hz he
  have hB : 0 < B := zero_lt_one.trans_le hb
  have h₁ : |exp e * (K z - L z - 2 * g z) * w z| ≤ B * (C * J) * (2 * ν) := by
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hw' : |w z| ≤ 2 * ν := abs_le.mpr (by constructor <;> linarith [(abs_le.mp hw).1,
      (abs_le.mp hw).2])
    exact mul_le_mul (mul_le_mul hE (h.gap z hz) (abs_nonneg _) hB.le) hw'
      (abs_nonneg _) (by positivity)
  have h₂ : |exp e * (w z - ν) * (2 * g z)| ≤ B * A * (2 * g z) := by
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (by positivity : 0 ≤ 2 * g z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hE hw (abs_nonneg _) hB.le) (by positivity)
  have h₃ : |(exp e - 1) * (2 * ν * g z)| ≤ 2 * B * A * g z + 2 * B * A * ν * C * J := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ν * g z)]
    have hb' : |exp e - 1| ≤ B * (A * (1 / ν + J)) :=
      (exponential_error hb hE).trans (mul_le_mul_of_nonneg_left he hB.le)
    apply (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 2 * ν * g z)).trans
    have aux := mul_le_mul_of_nonneg_left (h.profile z hz)
      (by positivity : 0 ≤ 2 * B * A * ν * J)
    rw [show B * (A * (1 / ν + J)) * (2 * ν * g z) =
      2 * B * A * g z + 2 * B * A * ν * J * g z by field_simp]
    linarith only [aux]
  rw [show source K L y w ν z - 2 * ν * g z =
    exp e * (K z - L z - 2 * g z) * w z + exp e * (w z - ν) * (2 * g z) +
    (exp e - 1) * (2 * ν * g z) by unfold source e; ring]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  change _ ≤ B * (4 * A + C + A * C) * (g z + 2 * ν * J)
  linarith only [show 0 ≤ B * (C + A * C) * g z by positivity,
    show 0 ≤ 8 * B * A * ν * J by positivity]

theorem endpoint_bound (h : LayerData g K L b d C) (ha : 1 ≤ A) (hn : A ≤ ν)
    (hy : |y b - ν| ≤ A) (hw : |w b - ν| ≤ A)
    (he : |exponent K y w ν b| ≤ A * (1 / ν + cumulative g b)) :
    |endpoint K y w ν b| ≤ errorFactor A C b := by
  obtain ⟨hb, hE⟩ := ceiling_bounds h ha hn (right_mem_Icc.mpr h.length.le) he
  rw [endpoint, abs_mul, abs_of_pos (exp_pos _)]
  have he' : |y b - w b| ≤ 2 * A := by
    have hu := abs_sub_le (y b) ν (w b)
    rw [abs_sub_comm ν] at hu
    linarith
  have hc := h.const_pos
  exact mul_le_mul hE (he'.trans (by nlinarith)) (abs_nonneg _) (zero_le_one.trans hb)

theorem factor_pos (h : LayerData g K L b d C) (ha : 1 ≤ A) :
    0 < errorFactor A C b := by
  have hc := h.const_pos
  have hp := zero_lt_one.trans_le ha
  unfold errorFactor ceiling
  positivity

end StellarReconstruction.LayerSource
