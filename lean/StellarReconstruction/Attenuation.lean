import StellarReconstruction.Sampling
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section IX. Propagation from inner depth b to outer depth a through
a layer common to both models. K may jump at equilibrium interfaces. -/

noncomputable section
namespace StellarReconstruction.Attenuation

open Set Filter MeasureTheory

/-- The inward Riccati equation is required only almost everywhere.
Absolute continuity of the slope rules out hidden jumps or singular drift. -/
structure Riccati (K : ℝ → ℝ) (lam a b : ℝ) (y : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval y a b
  ode : ∀ᵐ z, z ∈ uIcc a b → HasDerivAt y (y z ^ 2 - K z * y z - lam) z

variable {a b lam ν C : ℝ} {K y₁ y₂ : ℝ → ℝ}

/-- The exponential of the primitive remains absolutely continuous. -/
theorem weight_ac {q : ℝ → ℝ} (hq : IntervalIntegrable q volume a b) :
    AbsolutelyContinuousOnInterval (fun z => Real.exp (-(∫ u in a..z, q u))) a b := by
  have hp := (hq.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  have hc := isCompact_uIcc.image_of_continuousOn hp.continuousOn
  obtain ⟨_, hl⟩ := Real.contDiff_exp.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact hc
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hp

theorem rate_integrable (hK : IntervalIntegrable K volume a b)
    (h₁ : Riccati K lam a b y₁) (h₂ : Riccati K lam a b y₂) :
    IntervalIntegrable (fun z => y₁ z + y₂ z - K z) volume a b :=
  (h₁.ac.continuousOn.intervalIntegrable.add h₂.ac.continuousOn.intervalIntegrable).sub hK

/-- Exact signed transport from the inner to the outer edge of the layer.
Both solutions use the same coefficient and angular eigenvalue. -/
theorem transport (hK : IntervalIntegrable K volume a b)
    (h₁ : Riccati K lam a b y₁) (h₂ : Riccati K lam a b y₂) :
    y₁ a - y₂ a =
      Real.exp (-(∫ z in a..b, y₁ z + y₂ z - K z)) * (y₁ b - y₂ b) := by
  have hq := rate_integrable hK h₁ h₂
  let W := fun z => Real.exp (-(∫ u in a..z, y₁ u + y₂ u - K u))
  have hg : AbsolutelyContinuousOnInterval (fun z => W z * (y₁ z - y₂ z)) a b :=
    (weight_ac hq).mul (h₁.ac.sub h₂.ac)
  have hd : ∀ᵐ z, z ∈ uIcc a b → HasDerivAt (fun x => W x * (y₁ x - y₂ x)) 0 z := by
    filter_upwards [hq.ae_hasDerivAt_integral, h₁.ode, h₂.ode] with z hqz h₁z h₂z
    intro hz
    have dw := (hqz hz a left_mem_uIcc).neg.exp
    refine (dw.fun_mul ((h₁z hz).fun_sub (h₂z hz))).congr_deriv ?_
    ring
  obtain ⟨d,hd'⟩ := hg.const_of_ae_hasDerivAt_zero hd
  have he := (hd' a left_mem_uIcc).trans (hd' b right_mem_uIcc).symm
  simpa only [W, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] using he

/-- A lower bound on both slopes and an upper bound on the common K
suffice for exponential attenuation. The bounds may fail on a null set. -/
theorem attenuation (hab : a ≤ b) (hK : IntervalIntegrable K volume a b)
    (h₁ : Riccati K lam a b y₁) (h₂ : Riccati K lam a b y₂)
    (hb : ∀ᵐ z, z ∈ Icc a b → ν - C ≤ y₁ z ∧ ν - C ≤ y₂ z ∧ K z ≤ C) :
    |y₁ a - y₂ a| ≤ Real.exp (-(2 * ν - 3 * C) * (b - a)) * |y₁ b - y₂ b| := by
  have hi : (∫ _ in a..b, 2 * ν - 3 * C) ≤ ∫ z in a..b, y₁ z + y₂ z - K z := by
    apply intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
      (rate_integrable hK h₁ h₂)
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hb] with z hz
    intro hz'
    obtain ⟨hp, hq, hk⟩ := hz hz'
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [transport hK h₁ h₂, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [Real.exp_le_exp, neg_mul, mul_comm (2 * ν - 3 * C)]
  exact neg_le_neg hi

/-- At physical multipoles the factor multiplying exp(-2 ℓ (b-a)) is
independent of ℓ whenever C and the layer are independent of ℓ. -/
theorem multipole_bound {l : ℕ} (hl : 2 ≤ l)
    (hab : a ≤ b) (hK : IntervalIntegrable K volume a b)
    (h₁ : Riccati K (Sampling.frequency l ^ 2) a b y₁)
    (h₂ : Riccati K (Sampling.frequency l ^ 2) a b y₂)
    (hb : ∀ᵐ z, z ∈ Icc a b → Sampling.frequency l - C ≤ y₁ z ∧
      Sampling.frequency l - C ≤ y₂ z ∧ K z ≤ C)
    (he₁ : |y₁ b - Sampling.frequency l| ≤ C) (he₂ : |y₂ b - Sampling.frequency l| ≤ C) :
    |y₁ a - y₂ a| ≤ (2 * C * Real.exp (3 * C * (b - a))) *
      Real.exp (-2 * (l : ℝ) * (b - a)) := by
  have hν : (l : ℝ) ≤ Sampling.frequency l := by
    have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hg : |y₁ b - y₂ b| ≤ 2 * C := by
    have hu := abs_sub_le (y₁ b) (Sampling.frequency l) (y₂ b)
    rw [abs_sub_comm (Sampling.frequency l)] at hu
    linarith
  refine (attenuation hab hK h₁ h₂ hb).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_comm (2 * C)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) hg (abs_nonneg _) (Real.exp_pos _).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hν) (sub_nonneg.mpr hab)]

end StellarReconstruction.Attenuation
