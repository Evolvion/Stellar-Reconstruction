import StellarReconstruction.Layer

/-! Section VII, Eq. (46). Transport of a difference of two Riccati
solutions with distinct coefficients. The slopes are absolutely continuous,
so no derivative at a phase boundary is required. -/

noncomputable section
namespace StellarReconstruction.LayerIdentity

open Layer Set Filter MeasureTheory RadiusLaws

variable {g K L y w : ℝ → ℝ} {ν b d C : ℝ}

/-- The exponential shift in the source exactly cancels the Laplace weight. -/
theorem cancel_shift (K y w : ℝ → ℝ) (ν z : ℝ) :
    Real.exp (-(2 * ν * z)) * Real.exp (exponent K y w ν z) =
      Real.exp (-(∫ u in (0 : ℝ)..z, y u + w u - K u)) := by
  rw [← Real.exp_add, exponent]
  congr 1
  ring

/-- Exact source identity at finite frequency. The integrating factor
removes the common drift and leaves precisely the coefficient mismatch. -/
theorem identity (h : LayerData g K L b d C) (hp : Pair K L y w ν d) :
    IntervalIntegrable (source K L y w ν) volume 0 b ∧
    y 0 - w 0 = Real.exp (-(2 * ν * b)) * endpoint K y w ν b +
      laplace (source K L y w ν) b (2 * ν) := by
  have sub : uIcc 0 b ⊆ uIcc 0 d := by
    rw [uIcc_of_le h.length.le, uIcc_of_le (h.length.trans h.margin).le]
    exact Icc_subset_Icc_right h.margin.le
  have hy := SlopeBound.restrict hp.left sub
  have hw := SlopeBound.restrict hp.right sub
  have pos : ∀ z ∈ uIcc 0 b, 0 < y z ∧ 0 < w z := by
    rw [uIcc_of_le (h.length.trans h.margin).le] at sub
    exact fun z hz => hp.pos z (sub hz)
  have hk := SlopeBound.coefficient_integrable hy (fun z hz => (pos z hz).1)
  have hl := SlopeBound.coefficient_integrable hw (fun z hz => (pos z hz).2)
  have hi := (hy.ac.continuousOn.intervalIntegrable.add
    hw.ac.continuousOn.intervalIntegrable).sub hk
  constructor
  · have hc : ContinuousOn (exponent K y w ν) (uIcc 0 b) :=
      (continuousOn_const.mul continuousOn_id).sub
        (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
    exact ((hk.sub hl).continuousOn_mul (Real.continuous_exp.comp_continuousOn hc)).mul_continuousOn hw.ac.continuousOn
  let W := fun z => Real.exp (-(∫ u in (0 : ℝ)..z, y u + w u - K u))
  let D := fun z => W z * (y z - w z)
  have hac : AbsolutelyContinuousOnInterval D 0 b :=
    (Attenuation.weight_ac hi).mul (hy.ac.sub hw.ac)
  have hs : laplace (source K L y w ν) b (2 * ν) =
      ∫ z in (0 : ℝ)..b, -deriv D z := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral, hy.ode, hw.ode] with z hq dy dw
    intro hz
    have hu := uIoc_subset_uIcc hz
    have dW : HasDerivAt W (W z * -(y z + w z - K z)) z := (hq hu 0 left_mem_uIcc).neg.exp
    have hd : HasDerivAt D (-(W z * (K z - L z) * w z)) z := by
      refine (dW.fun_mul ((dy hu).fun_sub (dw hu))).congr_deriv ?_
      ring
    rw [hd.deriv, neg_neg, source, ← mul_assoc, ← mul_assoc, cancel_shift]
  have he : Real.exp (-(2 * ν * b)) * endpoint K y w ν b = D b := by
    rw [endpoint, ← mul_assoc, cancel_shift]
  have h0 : D 0 = y 0 - w 0 := by simp [D, W]
  rw [he, hs, intervalIntegral.integral_neg, hac.integral_deriv_eq_sub, h0]
  ring

end StellarReconstruction.LayerIdentity
