import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Section 5. Integrate the linear equation directly against its hyperbolic
kernel. The functions extend through the exterior starting sphere at t = 0.
Only nonnegative depths are compared. -/

noncomputable section
namespace StellarReconstruction.Duhamel

open Set Filter Topology

/-- B' = D and D' = B + 2 b in the inward depth coordinate. -/
structure Solves (B D b : ℝ → ℝ) : Prop where
  first : ∀ t, 0 ≤ t → HasDerivAt B (D t) t
  second : ∀ t, 0 ≤ t → HasDerivAt D (B t + 2 * b t) t

variable {B D b : ℝ → ℝ}

/-- The two terms containing D cancel under differentiation. -/
theorem kernel_derivative (sol : Solves B D b) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x => Real.cosh (t - x) * B x + Real.sinh (t - x) * D x)
      (2 * (Real.sinh (t - u) * b u)) u := by
  have du := (hasDerivAt_id' u).const_sub t
  convert (du.cosh.fun_mul (sol.first u hu)).fun_add
    (du.sinh.fun_mul (sol.second u hu)) using 1
  ring

/-- Formula (26), starting at the common exterior sphere. -/
theorem explicit_formula (sol : Solves B D b) (hb : ContinuousOn b (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    B t = B 0 * Real.cosh t + D 0 * Real.sinh t +
      2 * ∫ u in (0 : ℝ)..t, Real.sinh (t - u) * b u := by
  let G := fun u => Real.cosh (t - u) * B u + Real.sinh (t - u) * D u
  let g := fun u => 2 * (Real.sinh (t - u) * b u)
  have incl : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have cont : ContinuousOn g (uIcc 0 t) :=
    continuousOn_const.mul
      ((Real.continuous_sinh.comp (continuous_const.sub continuous_id')).continuousOn.mul
        (hb.mono incl))
  have der : ∀ u ∈ uIcc 0 t, HasDerivAt G (g u) u :=
    fun u hu => kernel_derivative sol t (incl hu)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable
  unfold g G at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [sub_self, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul,
    add_zero, sub_zero] at h
  rw [h]
  ring

/-- Common forcing and common Cauchy data give identical trajectories.
No growth restriction is imposed at the center. -/
theorem unique {C E : ℝ → ℝ} (s₁ : Solves B D b) (s₂ : Solves C E b)
    (hb : ContinuousOn b (Ici 0)) (hB : B 0 = C 0) (hD : D 0 = E 0) :
    EqOn B C (Ici 0) ∧ EqOn D E (Ici 0) := by
  have h : EqOn B C (Ici 0) := by
    intro t ht
    rw [explicit_formula s₁ hb ht, explicit_formula s₂ hb ht, hB, hD]
  refine ⟨h, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le (show 0 ≤ t from ht) with he | hp
  · exact he ▸ hD
  have ev : C =ᶠ[𝓝 t] B := eventually_of_mem (Ici_mem_nhds hp) fun _ hx => (h hx).symm
  exact ((s₁.first t ht).congr_of_eventuallyEq ev).unique (s₂.first t ht)

end StellarReconstruction.Duhamel
