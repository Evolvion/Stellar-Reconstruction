import StellarReconstruction.Layer

/-! Section VII. Compare the integrated exponents for two distinct Riccati
coefficients. The surface layer contributes its cumulative mass only. -/

noncomputable section
namespace StellarReconstruction.LayerExponent

open Layer Set MeasureTheory Filter SlopeBound AdSTransport

variable {g K L : ℝ → ℝ} {b d C z : ℝ}

theorem mass_nonneg (h : Material g b) (hz : z ∈ Icc 0 b) :
    0 ≤ cumulative g z := by
  rcases hz.1.eq_or_lt with rfl | hz'
  · simp [cumulative]
  · exact (h.mass z ⟨hz', hz.2⟩).le

theorem mass_mono (h : Material g b) (hz : z ∈ Icc 0 b) {u : ℝ} (hu : u ∈ Icc 0 z) :
    cumulative g u ≤ cumulative g z := by
  have hc : ContinuousOn g (uIcc 0 z) := by
    rw [uIcc_of_le hz.1]
    exact h.cont.mono (Icc_subset_Icc_right hz.2)
  apply intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 _ hc.intervalIntegrable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact h.nonneg t ⟨ht.1.le, ht.2.trans hz.2⟩

/-- Integrating the pointwise error in (45) yields a bound proportional
to J(z), with no division by the density at z. -/
theorem gap_integral (h : LayerData g K L b d C) (hz : z ∈ Icc 0 b)
    (hi : IntervalIntegrable K volume 0 z) (hj : IntervalIntegrable L volume 0 z) :
    |(∫ u in (0 : ℝ)..z, K u) - ∫ u in (0 : ℝ)..z, L u| ≤
      (2 + C * b) * cumulative g z := by
  have hc : ContinuousOn g (uIcc 0 z) := by
    rw [uIcc_of_le hz.1]
    exact h.cont.mono (Icc_subset_Icc_right hz.2)
  have hg := hc.intervalIntegrable (μ := volume)
  have bound : ∀ u ∈ Icc 0 z, |K u - L u| ≤ 2 * g u + C * cumulative g z := by
    intro u hu
    have hu' := Icc_subset_Icc_right hz.2 hu
    have he := h.gap u hu'
    have hm := mul_le_mul_of_nonneg_left (mass_mono h.toMaterial hz hu) h.const_pos.le
    have hn := h.nonneg u hu'
    rw [abs_le] at he ⊢
    constructor <;> linarith
  rw [← intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.abs_integral_le_integral_abs hz.1).trans ?_
  refine (intervalIntegral.integral_mono_on hz.1 (hi.sub hj).abs
    ((hg.const_mul 2).add intervalIntegrable_const) bound).trans ?_
  rw [intervalIntegral.integral_add (hg.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have ha := mul_le_mul_of_nonneg_right hz.2
    (mul_nonneg h.const_pos.le (mass_nonneg h.toMaterial hz))
  unfold cumulative at *
  linarith

/-- Average the integrated identity (44) for each profile. The mismatch
of the material coefficients contributes half the integral of K−L. -/
theorem pointwise_error (h : LayerData g K L b d C) {ν U : ℝ} {y w : ℝ → ℝ}
    (hν : 0 < ν) (hlarge : 2 * U ≤ ν) (hp : Pair K L y w ν d)
    (hy : ∀ u ∈ Icc 0 b, |y u - ν| ≤ U)
    (hw : ∀ u ∈ Icc 0 b, |w u - ν| ≤ U) (hz : z ∈ Icc 0 b) :
    |exponent K y w ν z| ≤ (4 * U + 2 * U ^ 2 * b) / ν +
      (2 + C * b) * cumulative g z / 2 := by
  have sub : uIcc 0 z ⊆ Icc 0 b := by
    rw [uIcc_of_le hz.1]
    exact Icc_subset_Icc_right hz.2
  have ext : uIcc 0 z ⊆ Icc 0 d := sub.trans (Icc_subset_Icc_right h.margin.le)
  have hext : uIcc 0 z ⊆ uIcc 0 d := by
    rw [uIcc_of_le (h.length.le.trans h.margin.le)]
    exact ext
  have h₁ := SlopeBound.restrict hp.left hext
  have h₂ := SlopeBound.restrict hp.right hext
  have hpos : ∀ u ∈ uIcc 0 z, 0 < y u ∧ 0 < w u := fun u hu => hp.pos u (ext hu)
  have hk := coefficient_integrable h₁ (fun u hu => (hpos u hu).1)
  have hl := coefficient_integrable h₂ (fun u hu => (hpos u hu).2)
  have hK := gap_integral h hz hk hl
  have h₁i := h₁.ac.continuousOn.intervalIntegrable (μ := volume)
  have h₂i := h₂.ac.continuousOn.intervalIntegrable (μ := volume)
  have hE := integrated_slope hν hz.1 hlarge h₁ (fun u hu => (hpos u hu).1)
    (fun u hu => hy u (sub hu))
  have hF := integrated_slope hν hz.1 hlarge h₂ (fun u hu => (hpos u hu).2)
    (fun u hu => hw u (sub hu))
  rw [intervalIntegral.integral_sub (h₁i.add h₁i) hk, intervalIntegral.integral_add h₁i h₁i,
    sub_zero] at hE
  rw [intervalIntegral.integral_sub (h₂i.add h₂i) hl, intervalIntegral.integral_add h₂i h₂i,
    sub_zero] at hF
  rw [exponent, intervalIntegral.integral_sub (h₁i.add h₂i) hk,
    intervalIntegral.integral_add h₁i h₂i]
  have hle : (4 * U + 2 * U ^ 2 * z) / ν ≤ (4 * U + 2 * U ^ 2 * b) / ν :=
    div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hz.2 (by positivity)) _) hν.le
  rw [abs_le] at hE hF hK ⊢
  constructor <;> linarith only [hE, hF, hK, hle]

/-- A single constant, independent of the frequency and the initial slopes,
controls both slopes and the exponent correction in the relative estimate. -/
theorem estimate (h : LayerData g K L b d C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (ν : ℝ) (y w : ℝ → ℝ), A ≤ ν → Pair K L y w ν d →
      ∀ z ∈ Icc 0 b, |y z - ν| ≤ A ∧ |w z - ν| ≤ A ∧
        |exponent K y w ν z| ≤ A * (1 / ν + cumulative g z) := by
  let U := C + 2 / (d - b)
  let A := max (max 1 (2 * U)) (max (4 * U + 2 * U ^ 2 * b) ((2 + C * b) / 2))
  have ha : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hu : 2 * U ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hm : 4 * U + 2 * U ^ 2 * b ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hn : (2 + C * b) / 2 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, ha, ?_⟩
  intro ν y w hν hp z hz
  have hv : 0 < ν := zero_lt_one.trans_le (ha.trans hν)
  have hlarge : U ≤ 2 * ν := by linarith
  have hy : ∀ u ∈ Icc 0 b, |y u - ν| ≤ U :=
    uniform hv h.const_pos.le h.margin hlarge hp.left (fun u hx => (hp.pos u hx).1)
      (Eventually.of_forall fun u hx => (h.bound u hx).1)
  have hw : ∀ u ∈ Icc 0 b, |w u - ν| ≤ U :=
    uniform hv h.const_pos.le h.margin hlarge hp.right (fun u hx => (hp.pos u hx).2)
      (Eventually.of_forall fun u hx => (h.bound u hx).2)
  have huA : U ≤ A := by linarith
  refine ⟨(hy z hz).trans huA, (hw z hz).trans huA, ?_⟩
  refine (pointwise_error h hv (hu.trans hν) hp hy hw hz).trans ?_
  rw [mul_add A, ← mul_div_assoc, mul_one]
  refine add_le_add (div_le_div_of_nonneg_right hm hv.le) ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hn (mass_nonneg h.toMaterial hz)

end StellarReconstruction.LayerExponent
