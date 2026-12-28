import StellarReconstruction.Attenuation
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Section VII. Positive Riccati solutions with an essentially bounded coefficient.
No uniform bound on the starting slope at the inner endpoint is required. -/

noncomputable section
namespace StellarReconstruction.SlopeBound

open Set Filter MeasureTheory Attenuation

variable {a b d ν C : ℝ} {K y y₁ y₂ : ℝ → ℝ}

/-- The projective slope is always in the closed unit interval. -/
def project (ν t : ℝ) : ℝ := (t - ν) / (t + ν)

theorem project_bound (hν : 0 < ν) {t : ℝ} (ht : 0 < t) : |project ν t| ≤ 1 := by
  rw [project, abs_div, abs_of_pos (add_pos ht hν), div_le_iff₀ (add_pos ht hν),
    one_mul, abs_le]
  constructor <;> linarith

theorem project_ac (hν : 0 < ν) (hy : AbsolutelyContinuousOnInterval y a b)
    (hp : ∀ z ∈ uIcc a b, 0 < y z) :
    AbsolutelyContinuousOnInterval (fun z => project ν (y z)) a b := by
  have hd : ContDiffOn ℝ 1 (project ν) (Ici 0) := by
    refine (contDiffOn_id.sub contDiffOn_const).div
      (contDiffOn_id.add contDiffOn_const) ?_
    intro z hz
    exact (add_pos_of_nonneg_of_pos hz hν).ne'
  have sub : y '' uIcc a b ⊆ Ici 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hp z hz).le
  have hc := isCompact_uIcc.image_of_continuousOn hy.continuousOn
  obtain ⟨_, hl⟩ := ((hd.locallyLipschitzOn (convex_Ici 0)).mono sub)
    |>.exists_lipschitzOnWith_of_compact hc
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hy

theorem project_deriv (hν : 0 < ν) {z k : ℝ} (hp : 0 < y z)
    (hd : HasDerivAt y (y z ^ 2 - k * y z - ν ^ 2) z) :
    HasDerivAt (fun x => project ν (y x))
      (2 * ν * project ν (y z) - k / 2 * (1 - project ν (y z) ^ 2)) z := by
  have hn := (add_pos hp hν).ne'
  refine ((hd.sub_const ν).fun_div (hd.add_const ν) hn).congr_deriv ?_
  unfold project
  field_simp
  ring

/-- Scalar version of the fundamental theorem of calculus with an a.e.
majorant. The comparison function is an antiderivative of the bound. -/
theorem abs_difference {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ z, z ∈ uIcc a b → |deriv f z| ≤ deriv g z) :
    |f b - f a| ≤ g b - g a := by
  rw [← hf.integral_deriv_eq_sub, ← hg.integral_deriv_eq_sub]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  apply intervalIntegral.integral_mono_ae_restrict hab
    hf.intervalIntegrable_deriv.abs hg.intervalIntegrable_deriv
  rw [uIcc_of_le hab] at hd
  exact (ae_restrict_iff' measurableSet_Icc).mpr hd

def weight (ν a z : ℝ) : ℝ := Real.exp (-(2 * ν * (z - a)))

theorem weight_deriv (ν a z : ℝ) :
    HasDerivAt (weight ν a) (weight ν a z * (-(2 * ν))) z := by
  have h := ((((hasDerivAt_id' z).sub_const a).const_mul (2 * ν)).neg).exp
  unfold weight
  simpa only [Pi.neg_apply, mul_one] using h

/-- The exponentially weighted projective slope eliminates the homogeneous
growth. Its derivative has absolute value at most C/2 times the weight. -/
theorem weighted_deriv (hν : 0 < ν) {z : ℝ} (hp : 0 < y z)
    (hd : HasDerivAt y (y z ^ 2 - K z * y z - ν ^ 2) z) (hk : |K z| ≤ C) :
    |deriv (fun x => weight ν a x * project ν (y x)) z| ≤
      deriv (fun x => -(C / (4 * ν)) * weight ν a x) z := by
  have hf : HasDerivAt (fun x => weight ν a x * project ν (y x))
      (weight ν a z * (-(K z / 2)) * (1 - project ν (y z) ^ 2)) z := by
    refine ((weight_deriv ν a z).fun_mul (project_deriv hν hp hd)).congr_deriv ?_
    ring
  have hg : HasDerivAt (fun x => -(C / (4 * ν)) * weight ν a x)
      (weight ν a z * (C / 2)) z := by
    refine ((weight_deriv ν a z).const_mul _).congr_deriv ?_
    field_simp
    ring
  have hw : 0 ≤ weight ν a z := (Real.exp_pos _).le
  have hsq : 0 ≤ 1 - project ν (y z) ^ 2 := by
    have := project_bound hν hp
    nlinarith [sq_abs (project ν (y z)), abs_nonneg (project ν (y z))]
  rw [hf.deriv, hg.deriv, abs_mul, abs_mul, abs_neg, abs_div, abs_of_nonneg hw,
    abs_of_nonneg hsq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_of_le_one_right (by positivity)
    (sub_le_self 1 (sq_nonneg (project ν (y z))))).trans
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk (by norm_num)) hw

theorem project_estimate (hν : 0 < ν) (hc : 0 ≤ C) (hab : a ≤ b)
    (hy : Riccati K (ν ^ 2) a b y) (hp : ∀ z ∈ uIcc a b, 0 < y z)
    (hk : ∀ᵐ z, z ∈ uIcc a b → |K z| ≤ C) :
    |project ν (y a)| ≤ Real.exp (-(2 * ν * (b - a))) + C / (4 * ν) := by
  have hw : AbsolutelyContinuousOnInterval (weight ν a) a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold weight
    fun_prop
  have hf := hw.fun_mul (project_ac hν hy.ac hp)
  have hg := hw.const_mul (-(C / (4 * ν)))
  have he : |weight ν a b * project ν (y b) - weight ν a a * project ν (y a)| ≤
      -(C / (4 * ν)) * weight ν a b - -(C / (4 * ν)) * weight ν a a := by
    apply abs_difference hab hf hg
    filter_upwards [hy.ode, hk] with z hdz hkz
    intro hz
    exact weighted_deriv hν (hp z hz) (hdz hz) (hkz hz)
  rw [show weight ν a a = 1 by simp [weight], one_mul, mul_one] at he
  have hm := abs_sub_le 0 (weight ν a b * project ν (y b)) (project ν (y a))
  have hw' : 0 < weight ν a b := Real.exp_pos _
  rw [zero_sub, abs_neg, zero_sub, abs_neg, abs_mul, abs_of_pos hw'] at hm
  have hu := mul_le_of_le_one_right hw'.le (project_bound hν (hp b right_mem_uIcc))
  have hn := mul_nonneg (show 0 ≤ C / (4 * ν) by positivity) hw'.le
  change _ ≤ weight ν a b + _
  linarith

/-- Localize an a.e. solution without imposing new regularity at endpoints. -/
theorem restrict {r t : ℝ} (hy : Riccati K (ν ^ 2) a b y)
    (hs : uIcc r t ⊆ uIcc a b) : Riccati K (ν ^ 2) r t y := by
  refine ⟨hy.ac.mono hs, ?_⟩
  filter_upwards [hy.ode] with z h
  exact fun hz => h (hs hz)

/-- Algebraic inversion in the stable range |w| ≤ 1/2. -/
theorem unproject (hν : 0 < ν) {t : ℝ} (ht : 0 < t)
    (hs : 4 * ν * |project ν t| ≤ C) (hlarge : C ≤ 2 * ν) : |t - ν| ≤ C := by
  have hw : |project ν t| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * ν)
    linarith
  have he : |project ν t| * (t + ν) = |t - ν| := by
    rw [project, abs_div, abs_of_pos (add_pos ht hν), div_mul_cancel₀ _ (add_pos ht hν).ne']
  have hu : t + ν ≤ 4 * ν := by
    have := mul_le_mul_of_nonneg_right hw (add_pos ht hν).le
    linarith [le_abs_self (t - ν)]
  rw [← he, mul_comm]
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans hs

/-- After a fixed positive margin between d and b, the starting datum at b
contributes at most 2/(b−d) to the uniform slope error. -/
theorem margin (hν : 0 < ν) (hdb : d < b) (had : a ≤ d) :
    4 * ν * Real.exp (-(2 * ν * (b - a))) ≤ 2 / (b - d) := by
  rw [Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (sub_pos.mpr hdb)]
  have he := Real.add_one_le_exp (2 * ν * (b - a))
  nlinarith [mul_nonneg hν.le (sub_nonneg.mpr had)]

/-- Quantitative uniform Riccati bound on [a,d] from data on [a,b]. -/
theorem uniform (hν : 0 < ν) (hc : 0 ≤ C) (hdb : d < b)
    (hlarge : C + 2 / (b - d) ≤ 2 * ν)
    (hy : Riccati K (ν ^ 2) a b y) (hp : ∀ z ∈ Icc a b, 0 < y z)
    (hk : ∀ᵐ z, z ∈ Icc a b → |K z| ≤ C) :
    ∀ x ∈ Icc a d, |y x - ν| ≤ C + 2 / (b - d) := by
  intro x hx
  have hxb := hx.2.trans hdb.le
  have sub : uIcc x b ⊆ Icc a b := by
    rw [uIcc_of_le hxb]
    exact Icc_subset_Icc_left hx.1
  have hy' := restrict (r := x) (t := b) hy (by rwa [uIcc_of_le (hx.1.trans hxb)])
  have hk' : ∀ᵐ z, z ∈ uIcc x b → |K z| ≤ C := by
    filter_upwards [hk] with z hz
    exact fun h => hz (sub h)
  have he := project_estimate hν hc hxb hy' (fun z hz => hp z (sub hz)) hk'
  apply unproject hν (hp x ⟨hx.1, hxb⟩) _ hlarge
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * ν)).trans ?_
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (4 : ℝ) * ν ≠ 0), add_comm]
  exact add_le_add_right (margin hν hdb hx.2) _

/-- For a strictly positive absolutely continuous solution, the ODE itself
implies local integrability of K, even when K has jumps. -/
theorem coefficient_integrable (hy : Riccati K (ν ^ 2) a b y)
    (hp : ∀ z ∈ uIcc a b, 0 < y z) : IntervalIntegrable K volume a b := by
  have hc := hy.ac.continuousOn
  have hi := ((((hc.pow 2).sub (continuousOn_const (c := ν ^ 2))).intervalIntegrable
    (μ := volume)).sub hy.ac.intervalIntegrable_deriv).mul_continuousOn
      (hc.inv₀ (fun z hz => (hp z hz).ne'))
  apply hi.congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [hy.ode] with z h
  intro hz
  have hz' := uIoc_subset_uIcc hz
  have hn := (hp z hz').ne'
  simp only [Pi.inv_apply, Pi.sub_apply, Pi.pow_apply, (h hz').deriv]
  field_simp
  ring

variable {L : ℝ → ℝ}

/-- The two profiles need only have a common coefficient on [a,d].
We allow independent coefficients on the inner margins (d,b]. -/
theorem common_layer (had : a ≤ d) (hdb : d < b)
    (h₁ : Riccati K (ν ^ 2) a b y₁) (h₂ : Riccati L (ν ^ 2) a b y₂)
    (hs : ∀ᵐ z, z ∈ Icc a d → K z = L z) :
    Riccati K (ν ^ 2) a d y₁ ∧ Riccati K (ν ^ 2) a d y₂ := by
  have sub : uIcc a d ⊆ uIcc a b := by
    rw [uIcc_of_le had, uIcc_of_le (had.trans hdb.le)]
    exact Icc_subset_Icc_right hdb.le
  refine ⟨restrict h₁ sub, h₂.ac.mono sub, ?_⟩
  filter_upwards [h₂.ode, hs] with z h hz
  intro hz'
  rw [hz (by rwa [uIcc_of_le had] at hz')]
  exact h (sub hz')

/-- Exponential attenuation in a common layer with a coefficient bound.
Unlike the basic comparison, no bounds on either initial slope are assumed. -/
theorem common_attenuation (hν : 0 < ν) (hc : 0 ≤ C) (had : a ≤ d) (hdb : d < b)
    (hlarge : C + 2 / (b - d) ≤ 2 * ν)
    (h₁ : Riccati K (ν ^ 2) a b y₁) (h₂ : Riccati L (ν ^ 2) a b y₂)
    (hp : ∀ z ∈ Icc a b, 0 < y₁ z ∧ 0 < y₂ z)
    (hk : ∀ᵐ z, z ∈ Icc a b → |K z| ≤ C ∧ |L z| ≤ C)
    (hs : ∀ᵐ z, z ∈ Icc a d → K z = L z) :
    |y₁ a - y₂ a| ≤ Real.exp (-(2 * ν - 3 * (C + 2 / (b - d))) * (d - a)) *
      |y₁ d - y₂ d| := by
  obtain ⟨u, v⟩ := common_layer had hdb h₁ h₂ hs
  have sub : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hdb.le
  have hK := coefficient_integrable u (by
    rw [uIcc_of_le had]
    exact fun z hz => (hp z (sub hz)).1)
  have he := uniform hν hc hdb hlarge h₁ (fun z hz => (hp z hz).1)
    (hk.mono fun _ h hz => (h hz).1)
  have hf := uniform hν hc hdb hlarge h₂ (fun z hz => (hp z hz).2)
    (hk.mono fun _ h hz => (h hz).2)
  apply attenuation had hK u v
  filter_upwards [hk] with z h
  intro hz
  have hm := (le_abs_self _).trans (h (sub hz)).1
  have hn : 0 < 2 / (b - d) := div_pos (by norm_num) (sub_pos.mpr hdb)
  exact ⟨by linarith [(abs_le.mp (he z hz)).1], by linarith [(abs_le.mp (hf z hz)).1],
    hm.trans (le_add_of_nonneg_right hn.le)⟩

/-- Substitution of the actual angular frequencies. All constants outside
exp(−2ℓ(d−a)) depend only on the common layer, the margin, and the bound C. -/
theorem multipole_attenuation {l : ℕ} (hl : 2 ≤ l)
    (hc : 0 ≤ C) (had : a ≤ d) (hdb : d < b)
    (hlarge : C + 2 / (b - d) ≤ 2 * (l : ℝ))
    (h₁ : Riccati K (Sampling.frequency l ^ 2) a b y₁)
    (h₂ : Riccati L (Sampling.frequency l ^ 2) a b y₂)
    (hp : ∀ z ∈ Icc a b, 0 < y₁ z ∧ 0 < y₂ z)
    (hk : ∀ᵐ z, z ∈ Icc a b → |K z| ≤ C ∧ |L z| ≤ C)
    (hs : ∀ᵐ z, z ∈ Icc a d → K z = L z) :
    |y₁ a - y₂ a| ≤ (2 * (C + 2 / (b - d)) * Real.exp (3 * (C + 2 / (b - d)) * (d - a))) *
      Real.exp (-2 * (l : ℝ) * (d - a)) := by
  have hreal : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hν : (l : ℝ) ≤ Sampling.frequency l := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hpos : 0 < Sampling.frequency l := by linarith
  have hlarge' := hlarge.trans (mul_le_mul_of_nonneg_left hν (by norm_num))
  have he := uniform hpos hc hdb hlarge' h₁ (fun z hz => (hp z hz).1)
    (hk.mono fun _ h hz => (h hz).1) d (right_mem_Icc.mpr had)
  have hf := uniform hpos hc hdb hlarge' h₂ (fun z hz => (hp z hz).2)
    (hk.mono fun _ h hz => (h hz).2) d (right_mem_Icc.mpr had)
  have hg : |y₁ d - y₂ d| ≤ 2 * (C + 2 / (b - d)) := by
    have hu := abs_sub_le (y₁ d) (Sampling.frequency l) (y₂ d)
    rw [abs_sub_comm (Sampling.frequency l)] at hu
    linarith
  refine (common_attenuation hpos hc had hdb hlarge' h₁ h₂ hp hk hs).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_comm (2 * (C + 2 / (b - d)))]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) hg (abs_nonneg _) (Real.exp_pos _).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hν) (sub_nonneg.mpr had)]

end StellarReconstruction.SlopeBound
