import StellarReconstruction.Growing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The principal solution of the string equation by reduction of order.
The companion solution U grows. The derivative V of U controls the tail
integral, which makes the principal solution tend to zero. -/

noncomputable section
namespace StellarReconstruction.Principal

open Set Metric MeasureTheory Filter Topology

variable {f q U V : ℝ → ℝ} {k x : ℝ}

def tail (U : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi x, (U t ^ 2)⁻¹

theorem positive (h : Growing.Solution q U V) (hx : 0 ≤ x) : 0 < U x :=
  lt_of_lt_of_le (by linarith) (h.lowU x hx)

theorem inv_cont (h : Growing.Solution q U V) : ContinuousOn U⁻¹ (Ici 0) :=
  h.contU.inv₀ (fun _ hx => (positive h hx).ne')

theorem weight_cont (h : Growing.Solution q U V) :
    ContinuousOn (fun t => (U t ^ 2)⁻¹) (Ici 0) :=
  (h.contU.pow 2).inv₀ (fun _ hx => pow_ne_zero _ (positive h hx).ne')

theorem flux_integral (h : Growing.Solution q U V) (hx : 0 ≤ x) :
    IntegrableOn (fun t => V t * (U t ^ 2)⁻¹) (Ioi x) ∧
    (∫ t in Ioi x, V t * (U t ^ 2)⁻¹) = (U x)⁻¹ := by
  have hc : ContinuousWithinAt (-U⁻¹) (Ici x) x :=
    ((inv_cont h).neg x hx).mono (Ici_subset_Ici.mpr hx)
  have hd : ∀ t ∈ Ioi x, HasDerivAt (-U⁻¹) (V t * (U t ^ 2)⁻¹) t := by
    intro t ht
    have hu := hx.trans_lt (mem_Ioi.mp ht)
    refine ((h.dU t hu).inv (positive h hu.le).ne').neg.congr_deriv ?_
    rw [neg_div, neg_neg, div_eq_mul_inv]
  have hp : ∀ t ∈ Ioi x, 0 ≤ V t * (U t ^ 2)⁻¹ := by
    intro t ht
    exact mul_nonneg (zero_le_one.trans (h.lowV t (hx.trans (mem_Ioi.mp ht).le)))
      (inv_nonneg.mpr (sq_nonneg _))
  have hg : Tendsto U atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := id) _ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (le_add_of_nonneg_left zero_le_one).trans (h.lowU t ht)
  have hl : Tendsto (-U⁻¹) atTop (𝓝 0) := by
    have hh := hg.inv_tendsto_atTop.neg
    rw [neg_zero] at hh
    exact hh
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hl, by
    simpa only [Pi.neg_apply, Pi.inv_apply, zero_sub, neg_neg] using
      integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hl⟩

theorem weight_integrable (h : Growing.Solution q U V) (hx : 0 ≤ x) :
    IntegrableOn (fun t => (U t ^ 2)⁻¹) (Ioi x) := by
  have hc := (weight_cont h).mono (Ioi_subset_Ici_iff.mpr hx)
  refine (flux_integral h hx).1.integrable.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hn := inv_nonneg.mpr (sq_nonneg (U t))
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact le_mul_of_one_le_left hn (h.lowV t (hx.trans (mem_Ioi.mp ht).le))

theorem tail_positive (h : Growing.Solution q U V) (hx : 0 ≤ x) : 0 < tail U x := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi x)] (fun t => (U t ^ 2)⁻¹) :=
    Eventually.of_forall (fun t => inv_nonneg.mpr (sq_nonneg _))
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (weight_integrable h hx)).mpr
  have hs : Ioi x ⊆ Function.support (fun t => (U t ^ 2)⁻¹) ∩ Ioi x := by
    intro t ht
    exact ⟨inv_ne_zero (pow_ne_zero _ (positive h (hx.trans (mem_Ioi.mp ht).le)).ne'), ht⟩
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem tail_deriv (h : Growing.Solution q U V) (hx : 0 < x) :
    HasDerivAt (tail U) (-(U x ^ 2)⁻¹) x := by
  have hi := weight_integrable h le_rfl
  have hc := (weight_cont h).mono Ioi_subset_Ici_self
  have hd := intervalIntegral.integral_hasDerivAt_right
    (a := 0) (b := x)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self))
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (Ioi_mem_nhds hx))
  apply (hd.const_sub (tail U 0)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with t ht
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi ht]
  exact (sub_sub_cancel _ _).symm

/-- On the positive axis V is increasing since its derivative is k f U.
Replacing V(t) by V(x) in the flux integral bounds the principal solution. -/
theorem principal_bound (hf : Inverse.Regular f) (hk : 0 < k)
    (h : Growing.Solution (fun t => k * f t) U V) (hx : 0 ≤ x) :
    U x * tail U x ≤ (V x)⁻¹ := by
  have hm : MonotoneOn V (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => k * f t * U t)
      (convex_Ici 0) h.contV ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (h.dV t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      exact (mul_pos (mul_pos hk (hf.pos t ht.le)) (positive h ht.le)).le
  have hp : 0 < V x := zero_lt_one.trans_le (h.lowV x hx)
  have hu := positive h hx
  have hc : V x * tail U x ≤ (U x)⁻¹ := by
    rw [tail, ← integral_const_mul, ← (flux_integral h hx).2]
    apply setIntegral_mono_on ((weight_integrable h hx).integrable.const_mul _)
      (flux_integral h hx).1 measurableSet_Ioi
    intro t ht
    have hx' := (mem_Ioi.mp ht).le
    exact mul_le_mul_of_nonneg_right (hm hx (hx.trans hx') hx')
      (inv_nonneg.mpr (sq_nonneg _))
  calc
    _ = (V x)⁻¹ * (U x * (V x * tail U x)) := by field_simp
    _ ≤ (V x)⁻¹ * (U x * (U x)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hu.le) (inv_nonneg.mpr hp.le)
    _ = _ := by rw [mul_inv_cancel₀ hu.ne', mul_one]

/-- A positive growing branch with unbounded derivative produces a
positive decaying branch on the entire nonnegative half-line. -/
theorem exists_decaying (hf : Inverse.Regular f) (hk : 0 < k)
    (h : Growing.Solution (fun t => k * f t) U V) (ht : Tendsto V atTop atTop) :
    ∃ Y P, WeylSolution.Decaying f k Y P := by
  let Y := fun t => U t * tail U t
  let P := fun t => V t * tail U t - (U t)⁻¹
  have hc : ContinuousOn (tail U) (Ici 0) :=
    (weight_integrable h le_rfl).continuousOn_Ici_primitive_Ioi
  have hy : ∀ t, 0 ≤ t → 0 < Y t := fun _ hx =>
    mul_pos (positive h hx) (tail_positive h hx)
  refine ⟨Y, P, h.contU.fun_mul hc, (h.contV.fun_mul hc).sub (inv_cont h), ?_, ?_, hy, ?_⟩
  · intro t hx
    have hu := positive h hx.le
    refine ((h.dU t hx).fun_mul (tail_deriv h hx)).congr_deriv ?_
    unfold P
    field_simp
    ring
  · intro t hx
    have hu := positive h hx.le
    refine (((h.dV t hx).fun_mul (tail_deriv h hx)).fun_sub
      ((h.dU t hx).fun_inv hu.ne')).congr_deriv ?_
    unfold Y
    ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ht.inv_tendsto_atTop ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t hx
      exact (hy t hx).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t hx
      exact principal_bound hf hk h hx

end StellarReconstruction.Principal
