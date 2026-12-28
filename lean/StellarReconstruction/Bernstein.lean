import StellarReconstruction.Cayley
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The canonical Weyl function of a complete Bernstein response in the
finite-measure normalization on [0,1]. Atoms at 0 and 1 supply the constant
and linear parts of the response, respectively. -/

noncomputable section
namespace StellarReconstruction.Bernstein

open Complex MeasureTheory Metric Set Filter Topology
abbrev Parameter := Set.Icc (0 : ℝ) 1

def denom (z : ℂ) (p : Parameter) : ℂ :=
  (p.val : ℂ) - (1 - (p.val : ℂ)) * z ^ 2

def kernel (z : ℂ) (p : Parameter) : ℂ := z / denom z p

def kernelDeriv (z : ℂ) (p : Parameter) : ℂ :=
  ((p.val : ℂ) + (1 - (p.val : ℂ)) * z ^ 2) / denom z p ^ 2

def weyl (μ : Measure Parameter) (z : ℂ) : ℂ := ∫ p, kernel z p ∂μ

def response (μ : Measure Parameter) (x : ℝ) : ℝ :=
  ∫ p, x / (p.val + (1 - p.val) * x) ∂μ

variable {z : ℂ}

/-- Clearing the denominator in the imaginary part yields a positive form. -/
theorem cross_pos (hz : 0 < z.im) (p : Parameter) :
    0 < z.im * (denom z p).re - z.re * (denom z p).im := by
  have hn : 0 < normSq z := normSq_pos.mpr (by rintro rfl; simp at hz)
  have hp : 0 < p.val + (1 - p.val) * normSq z := by
    rcases p.property.2.eq_or_lt with he | hl
    · simp [he]
    exact add_pos_of_nonneg_of_pos p.property.1 (mul_pos (sub_pos.mpr hl) hn)
  have he : z.im * (denom z p).re - z.re * (denom z p).im =
      z.im * (p.val + (1 - p.val) * normSq z) := by
    simp only [denom, normSq_apply, sq, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im]
    ring
  exact he.symm ▸ mul_pos hz hp

theorem denom_ne (hz : 0 < z.im) (p : Parameter) : denom z p ≠ 0 := by
  intro hd
  have h := cross_pos hz p
  simp [hd] at h

theorem kernel_pos (hz : 0 < z.im) (p : Parameter) : 0 < (kernel z p).im := by
  rw [kernel, div_im, ← sub_div]
  exact div_pos (cross_pos hz p) (normSq_pos.mpr (denom_ne hz p))

theorem kernel_deriv (hz : 0 < z.im) (p : Parameter) :
    HasDerivAt (fun w => kernel w p) (kernelDeriv z p) z := by
  have hi := hasDerivAt_id' z
  have hd : HasDerivAt (fun w => denom w p) (-((1 - (p.val : ℂ)) * (1*z + z*1))) z := by
    simp only [denom, sq]
    exact ((hi.fun_mul hi).const_mul _).const_sub _
  refine (hi.fun_div hd (denom_ne hz p)).congr_deriv ?_
  unfold kernelDeriv denom
  ring

theorem kernel_cont (hz : 0 < z.im) : Continuous (kernel z) := by
  unfold kernel denom
  fun_prop (disch := exact denom_ne hz)

theorem kernelDeriv_cont (hz : 0 < z.im) : Continuous (kernelDeriv z) := by
  unfold kernelDeriv denom
  fun_prop (disch := intro p; exact pow_ne_zero _ (denom_ne hz p))

theorem kernelDeriv_bound {s : Set ℂ} (hs : IsCompact s)
    (hu : ∀ w ∈ s, 0 < w.im) : ∃ C : ℝ, ∀ w ∈ s, ∀ p : Parameter, ‖kernelDeriv w p‖ ≤ C := by
  have hc : ContinuousOn (fun x : ℂ × Parameter => kernelDeriv x.1 x.2)
      (s ×ˢ (univ : Set Parameter)) := by
    unfold kernelDeriv denom
    fun_prop (disch := intro x hx; exact pow_ne_zero _ (denom_ne (hu x.1 hx.1) x.2))
  obtain ⟨C,hC⟩ := (hs.prod isCompact_univ).exists_bound_of_continuousOn hc
  exact ⟨C, fun w hw p => hC (w,p) ⟨hw, mem_univ _⟩⟩

theorem kernel_integrable (μ : Measure Parameter) [IsFiniteMeasure μ] (hz : 0 < z.im) :
    Integrable (kernel z) μ :=
  (kernel_cont hz).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Uniform domination on a closed disk times the compact parameter interval
permits differentiation under the integral for an arbitrary finite measure. -/
theorem weyl_deriv (μ : Measure Parameter) [IsFiniteMeasure μ] (hz : 0 < z.im) :
    HasDerivAt (weyl μ) (∫ p, kernelDeriv z p ∂μ) z := by
  have hn : {w : ℂ | 0 < w.im} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_im).mem_nhds hz
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp hn
  obtain ⟨C,hC⟩ := kernelDeriv_bound (isCompact_closedBall z r) (fun _ hw => hu hw)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := kernelDeriv) (bound := fun _ => C) (closedBall_mem_nhds z hr)
    (Filter.eventually_of_mem hn (fun _ hw => (kernel_cont hw).aestronglyMeasurable))
    (kernel_integrable μ hz) (kernelDeriv_cont hz).aestronglyMeasurable
    (ae_of_all μ fun p w hw => hC w hw p) (integrable_const C)
    (ae_of_all μ fun p _ hw => kernel_deriv (hu hw) p)).2

theorem herglotz (μ : Measure Parameter) [IsFiniteMeasure μ] : Cayley.Herglotz (weyl μ) := by
  refine ⟨fun _ hz => (weyl_deriv μ hz).differentiableAt.differentiableWithinAt, ?_⟩
  intro w hw
  change 0 ≤ RCLike.im (∫ p, kernel w p ∂μ)
  rw [← integral_im (kernel_integrable μ hw)]
  exact integral_nonneg (fun p => (kernel_pos hw p).le)

theorem imaginary (μ : Measure Parameter) {t : ℝ} (ht : 0 < t) :
    weyl μ (I * ↑t) = I / ↑t * ↑(response μ (t ^ 2)) := by
  rw [weyl, response, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all μ (fun p => ?_)
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  unfold kernel denom
  push_cast
  rw [mul_pow, I_sq, neg_one_mul, mul_neg, sub_neg_eq_add, ← mul_div_assoc]
  congr 1
  field_simp

end StellarReconstruction.Bernstein
