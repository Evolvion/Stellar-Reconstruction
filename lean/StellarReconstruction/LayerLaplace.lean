import StellarReconstruction.Layer

/-! Section VII. Weighted error bounds for (42). The estimate is relative
even when the density vanishes to infinite order at the surface. -/

noncomputable section
namespace StellarReconstruction.LayerLaplace

open Layer Set Filter MeasureTheory Sampling RadiusLaws Topology

variable {g : ℝ → ℝ} {b : ℝ}

theorem integrable (h : Material g b) : IntervalIntegrable g volume 0 b :=
  (show ContinuousOn g (uIcc 0 b) by rw [uIcc_of_le h.length.le]; exact h.cont).intervalIntegrable

/-- Integration by parts retains a nonnegative endpoint contribution. -/
theorem parts (h : Material g b) (k : ℝ) :
    laplace g b k = Real.exp (-(k * b)) * cumulative g b + k * laplace (cumulative g) b k := by
  let w := fun z => Real.exp (-(k * z))
  have hg := integrable h
  have hc : ContinuousOn (cumulative g) (uIcc 0 b) :=
    intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  have hw : Continuous w := by unfold w; fun_prop
  have dw : ∀ x ∈ Ioo (min 0 b) (max 0 b), HasDerivAt w (-k * w x) x := by
    intro x _
    unfold w
    convert (((hasDerivAt_id' x).const_mul k).fun_neg.exp) using 1
    ring
  have dj : ∀ x ∈ Ioo (min 0 b) (max 0 b), HasDerivAt (cumulative g) (g x) x := by
    rw [min_eq_left h.length.le, max_eq_right h.length.le]
    intro x hx
    have sub : uIcc 0 x ⊆ uIcc 0 b := by
      rw [uIcc_of_le hx.1.le, uIcc_of_le h.length.le]
      exact Icc_subset_Icc_right hx.2.le
    exact intervalIntegral.integral_hasDerivAt_right (hg.mono_set sub)
      ((h.cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (h.cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u' := fun z => -k * w z) hw.continuousOn hc dw dj
    ((hw.intervalIntegrable 0 b).const_mul _) hg
  have hj : cumulative g 0 = 0 := by simp [cumulative]
  simp_rw [mul_assoc (-k), intervalIntegral.integral_const_mul, hj, mul_zero, sub_zero,
    neg_mul, sub_neg_eq_add] at he
  exact he

theorem cumulative_bound (h : Material g b) (k : ℝ) :
    k * laplace (cumulative g) b k ≤ laplace g b k := by
  rw [parts h k]
  exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (h.mass b ⟨h.length, le_rfl⟩).le)

theorem laplace_pos (h : Material g b) {k : ℝ} (hk : 0 ≤ k) : 0 < laplace g b k :=
  (mul_pos (Real.exp_pos _) (h.mass b ⟨h.length, le_rfl⟩)).trans_le
    (laplace_bounds (integrable h) h.nonneg h.length le_rfl hk).1

/-- The weighted integral of the pointwise error is at most 2D times the
Laplace transform, without the leading frequency factor. -/
theorem integral_error (h : Material g b) {k D : ℝ} (hd : 0 < D)
    {F : ℝ → ℝ} (hi : IntervalIntegrable F volume 0 b)
    (herr : ∀ z ∈ Icc 0 b, |F z - k * g z| ≤ D * (g z + k * cumulative g z)) :
    |laplace F b k - k * laplace g b k| ≤ 2 * D * laplace g b k := by
  let w := fun z => Real.exp (-(k * z))
  have cw : ContinuousOn w (uIcc 0 b) := by unfold w; fun_prop
  have hg := integrable h
  have hwg := hg.continuousOn_mul cw
  have cj : ContinuousOn (cumulative g) (uIcc 0 b) :=
    intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  have hwj := (cj.intervalIntegrable (μ := volume)).continuousOn_mul cw
  let bound := fun z => D * (w z * g z + k * (w z * cumulative g z))
  have hb : IntervalIntegrable bound volume 0 b := (hwg.add (hwj.const_mul k)).const_mul D
  have he : |laplace F b k - k * laplace g b k| ≤ ∫ z in (0 : ℝ)..b, bound z := by
    change |(∫ z in (0 : ℝ)..b, w z * F z) - k * ∫ z in (0 : ℝ)..b, w z * g z| ≤ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hi.continuousOn_mul cw) (hwg.const_mul k), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le h.length.le (.of_forall ?_) hb
    intro z hz
    have hw : 0 < w z := Real.exp_pos _
    rw [Real.norm_eq_abs, mul_left_comm k, ← mul_sub, abs_mul, abs_of_pos hw]
    apply (mul_le_mul_of_nonneg_left (herr z (Ioc_subset_Icc_self hz)) hw.le).trans
    unfold bound
    exact le_of_eq (by ring)
  refine he.trans ?_
  unfold bound
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hwg (hwj.const_mul k), intervalIntegral.integral_const_mul]
  change D * (laplace g b k + k * laplace (cumulative g) b k) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (cumulative_bound h k) hd.le]

/-- A nonasymptotic relative bound. The endpoint contribution is controlled
using just the total mass of g on the layer. -/
theorem error_bound (h : Material g b) {k D E δ : ℝ} (hk : 0 < k) (hd : 0 < D)
    {F : ℝ → ℝ} (hi : IntervalIntegrable F volume 0 b) (he : |E| ≤ D)
    (herr : ∀ z ∈ Icc 0 b, |F z - k * g z| ≤ D * (g z + k * cumulative g z))
    (eq : δ = Real.exp (-(k * b)) * E + laplace F b k) :
    |δ / (k * laplace g b k) - 1| ≤ (D / cumulative g b + 2 * D) / k := by
  have hj := h.mass b ⟨h.length, le_rfl⟩
  have hl := laplace_pos h hk.le
  have hend : |Real.exp (-(k * b)) * E| ≤ D / cumulative g b * laplace g b k := by
    have low : Real.exp (-(k * b)) * cumulative g b ≤ laplace g b k :=
      (laplace_bounds (integrable h) h.nonneg h.length le_rfl hk.le).1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left low (div_pos hd hj).le)
    exact le_of_eq (by field_simp)
  have heq : |δ - k * laplace g b k| ≤ (D / cumulative g b + 2 * D) * laplace g b k := by
    rw [eq, add_sub_assoc, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hend (integral_error h hd hi herr))
  have hpos := mul_pos hk hl
  rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos hk]
  refine (mul_le_mul_of_nonneg_right heq hk.le).trans (le_of_eq ?_)
  ring

theorem relative (h : Material g b) {δ E : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {D : ℝ} (hd : 0 < D)
    (hs : ∀ᶠ l in atTop, IntervalIntegrable (F l) volume 0 b ∧ |E l| ≤ D ∧
      (∀ z ∈ Icc 0 b, |F l z - 2 * frequency l * g z| ≤
        D * (g z + 2 * frequency l * cumulative g z)) ∧
      δ l = Real.exp (-(2 * frequency l * b)) * E l + laplace (F l) b (2 * frequency l)) :
    Relative δ (fun l => 2 * frequency l * laplace g b (2 * frequency l)) := by
  have ht := frequency_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hp := ht.eventually (eventually_gt_atTop 0)
  refine ⟨fun l => δ l / (2 * frequency l * laplace g b (2 * frequency l)), ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := D / cumulative g b + 2 * D)).div_atTop ht)
    filter_upwards [hp, hs] with l hk hl
    rw [Real.norm_eq_abs]
    exact error_bound h hk hd hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  · filter_upwards [hp] with l hk
    exact (mul_div_cancel₀ _ (mul_pos hk (laplace_pos h hk.le)).ne').symm

end StellarReconstruction.LayerLaplace
