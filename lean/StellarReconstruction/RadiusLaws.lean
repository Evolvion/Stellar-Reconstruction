import StellarReconstruction.Sampling
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace StellarReconstruction.RadiusLaws
open Filter Set MeasureTheory Topology Real Sampling

/-! Sections VIII–IX. Radius identifiability and limits after exterior matching. -/

variable {M a R T : ℝ}

/-- The flat rate in equation (51), and its exact inverse. -/
def flatRate (M R : ℝ) : ℝ := arcosh (R / M - 1) - log 2

theorem flat_inverse (hM : 0 < M) (hR : 2 * M < R) :
    M * (1 + cosh (flatRate M R + log 2)) = R := by
  have hx : 1 ≤ R / M - 1 := by
    have := (lt_div_iff₀ hM).mpr hR
    linarith
  rw [flatRate, sub_add_cancel, cosh_arcosh hx]
  field_simp
  ring

/-- Schwarzschild–AdS radial factor with a = 1 / L². -/
def q (M a r : ℝ) : ℝ := 1 - 2 * M / r + a * r ^ 2

def integrand (M a r : ℝ) : ℝ := 1 / (r * √(q M a r))

def adsDepth (M a R : ℝ) : ℝ := ∫ r in Ioi R, integrand M a r

/-- A positive quadratic lower bound on the entire exterior, even for R < 2M. -/
theorem exterior_lower (hM : 0 < M) (hR : 0 < R) {c : ℝ} (hc : c ≤ a)
    (hcR : c * R ^ 2 ≤ q M a R) {r : ℝ} (hr : R ≤ r) : c * r ^ 2 ≤ q M a r := by
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 2 * M by positivity) hR hr
  have h₂ := mul_nonneg (sub_nonneg.mpr hc)
    (sub_nonneg.mpr (pow_le_pow_left₀ hR.le hr 2))
  unfold q at *
  linarith

theorem exterior_positive (hM : 0 < M) (ha : 0 < a) (hR : 0 < R) (hq : 0 < q M a R)
    {r : ℝ} (hr : R ≤ r) : 0 < q M a r := by
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 2 * M by positivity) hR hr
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hr 2) ha.le
  unfold q at *
  linarith

theorem integrand_continuous (hM : 0 < M) (ha : 0 < a) (hR : 0 < R)
    (hq : 0 < q M a R) : ContinuousOn (integrand M a) (Ici R) := by
  have hr : ∀ r ∈ Ici R, 0 < r := fun _ h => hR.trans_le h
  have hq' : ContinuousOn (q M a) (Ici R) :=
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun r h => (hr r h).ne'))).add (continuousOn_const.mul (continuousOn_id.pow 2))
  exact continuousOn_const.div (continuousOn_id.mul hq'.sqrt)
    fun r h => (mul_pos (hr r h) (Real.sqrt_pos.mpr (exterior_positive hM ha hR hq h))).ne'

/-- The integrand in equation (48) is integrable by comparison with r⁻². -/
theorem integrand_integrable (hM : 0 < M) (ha : 0 < a) (hR : 0 < R) (hq : 0 < q M a R) :
    IntegrableOn (integrand M a) (Ioi R) := by
  let c := min a (q M a R / R ^ 2)
  have hc : 0 < c := lt_min ha (by positivity)
  have hcR : c * R ^ 2 ≤ q M a R := (le_div_iff₀ (by positivity : 0 < R ^ 2)).mp (min_le_right _ _)
  have hcont := (integrand_continuous hM ha hR hq).mono Ioi_subset_Ici_self
  have major := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR
  apply (major.const_mul (√c)⁻¹).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hr' : R ≤ r := le_of_lt hr
  have pos := hR.trans_le hr'
  have hs : √c * r ≤ √(q M a r) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact exterior_lower hM hR (min_le_left _ _) hcR hr'
  have lower := mul_le_mul_of_nonneg_left hs pos.le
  rw [integrand, Real.norm_of_nonneg (by positivity), Real.rpow_neg pos.le, Real.rpow_two]
  calc
    _ ≤ 1 / (r * (√c * r)) := div_le_div_of_nonneg_left zero_le_one (by positivity) lower
    _ = _ := by field_simp

theorem ads_strict (hM : 0 < M) (ha : 0 < a) (hR : 0 < R)
    (hq : 0 < q M a R) (hlt : R < T) : adsDepth M a T < adsDepth M a R := by
  apply sub_pos.mp
  rw [adsDepth, adsDepth, intervalIntegral.integral_Ioi_sub_Ioi
    (integrand_integrable hM ha hR hq) hlt.le]
  apply intervalIntegral.integral_pos hlt
    ((integrand_continuous hM ha hR hq).mono Icc_subset_Ici_self)
  · intro r hr
    have := hR.trans hr.1
    unfold integrand
    positivity
  · exact ⟨R, left_mem_Icc.mpr hlt.le, by unfold integrand; positivity⟩

theorem ads_injective (hM : 0 < M) (ha : 0 < a) :
    InjOn (adsDepth M a) {r | 0 < r ∧ 0 < q M a r} := by
  intro r hr t ht he
  rcases lt_trichotomy r t with h | h | h
  · exact False.elim ((ads_strict hM ha hr.1 hr.2 h).ne he.symm)
  · exact h
  · exact False.elim ((ads_strict hM ha ht.1 ht.2 h).ne he)

/-- The angular frequencies grow as ℓ, including the normalization used in (49). -/
theorem frequency_lower {l : ℕ} (hl : 2 ≤ l) : (l : ℝ) ≤ frequency l := by
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem frequency_top : Tendsto frequency atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2] with l hl using frequency_lower hl

theorem frequency_ratio : Tendsto (fun l : ℕ => frequency l / l) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := ht.const_add 1
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 2] with l hl
    have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    rw [le_div_iff₀ hl', one_mul]
    exact frequency_lower hl
  · filter_upwards [eventually_ge_atTop 2] with l hl
    have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    rw [div_le_iff₀ hl', add_mul, one_mul, div_mul_cancel₀ _ hl'.ne']
    exact (frequency_bounds hl).2

theorem double_degree_top : Tendsto (fun l : ℕ => 2 * (l : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)

/-- A polynomial prefactor 4ν has zero exponential rate. -/
theorem log_frequency :
    Tendsto (fun l : ℕ => log (4 * frequency l) / (2 * l)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (frequency_top.const_mul_atTop (show (0 : ℝ) < 4 by norm_num))
  have hh := h.mul (frequency_ratio.const_mul 2)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [frequency_top.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with l hν hl
  dsimp
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  field_simp
  ring

variable {F δ K D : ℕ → ℝ} {β C b S : ℝ}

/-- The two renormalizations in Section IX remove the exponential and the
additional mode-matching factor 1/(4ν) present in the flat problem. -/
def flatTail (K : ℕ → ℝ) (b : ℝ) (l : ℕ) : ℝ :=
  4 * frequency l * K l * exp (-((2 * (l : ℝ) + 1) * b))

def adsTail (D : ℕ → ℝ) (S : ℝ) (l : ℕ) : ℝ :=
  D l * exp (2 * frequency l * S)

/-- F and the finite-radius gap δ agree up to a relative error tending to zero. -/
def Relative (F δ : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 1) ∧ ∀ᶠ l in atTop, F l = δ l * e l

theorem transfer_log (h : Relative F δ)
    (hp : ∀ᶠ l in atTop, 0 < δ l)
    (hs : Tendsto (fun l : ℕ => log (δ l) / (2 * l)) atTop (𝓝 0)) :
    (∀ᶠ l in atTop, F l ≠ 0) ∧
    Tendsto (fun l : ℕ => log (F l) / (2 * l)) atTop (𝓝 0) := by
  obtain ⟨e, he, heq⟩ := h
  have he' := he.eventually_ne one_ne_zero
  have hh := hs.add ((he.log one_ne_zero).div_atTop double_degree_top)
  rw [add_zero] at hh
  constructor
  · filter_upwards [hp, heq, he'] with l hd heq' hn
    rw [heq']
    exact mul_ne_zero hd.ne' hn
  · apply hh.congr'
    filter_upwards [hp, heq, he'] with l hd heq' hn
    rw [heq', Real.log_mul hd.ne' hn, add_div]

/-- Section IX recovers both the leading coefficient and the edge exponent. -/
theorem surface_limits (h : Relative F δ) (hc : 0 < C)
    (hedge : Tendsto (fun l : ℕ => (2 * frequency l) ^ β * δ l) atTop (𝓝 C)) :
    Tendsto (fun l : ℕ => (2 * frequency l) ^ β * F l) atTop (𝓝 C) ∧
    Tendsto (fun l : ℕ => -log (F l) / log (2 * frequency l)) atTop (𝓝 β) := by
  obtain ⟨e, he, heq⟩ := h
  have hprod := hedge.mul he
  rw [mul_one] at hprod
  have ht : Tendsto (fun l : ℕ => (2 * frequency l) ^ β * F l) atTop (𝓝 C) := by
    apply hprod.congr'
    filter_upwards [heq] with l hl
    rw [hl, mul_assoc]
  refine ⟨ht, ?_⟩
  have hν := frequency_top.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  have hlog := Real.tendsto_log_atTop.comp hν
  have hh := ((ht.log hc.ne').div_atTop hlog).const_sub β
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [ht.eventually_ne hc.ne', hν.eventually (eventually_gt_atTop 1)] with l hn hl
  have hp : 0 < 2 * frequency l := zero_lt_one.trans hl
  have hne := (Real.log_pos hl).ne'
  dsimp
  rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), Real.log_rpow hp]
  field_simp
  ring

/-- Exterior transport for AdS. A vanishing additive error in the exponent
of the vacuum attenuation gives a relative error tending to zero. -/
theorem ads_matching {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (hm : ∀ᶠ l in atTop, D l = δ l * exp (-(2 * frequency l * S) + err l)) :
    Relative (adsTail D S) δ := by
  refine ⟨fun l => exp (err l), ?_, ?_⟩
  · simpa only [Real.exp_zero] using he.rexp
  · filter_upwards [hm] with l hl
    rw [adsTail, hl, mul_assoc, ← Real.exp_add, add_right_comm, neg_add_cancel, zero_add]

/-- Match flat exterior modes by (53). Here ratio = P̂/Q̂ and gap = y⋆ − yQ.
Equation (54) and the two leading slope estimates suffice for the prefactor. -/
theorem flat_matching {ratio gap : ℕ → ℝ}
    (hm : ∀ᶠ l in atTop, K l = (1/2 : ℝ) * ratio l * (δ l / gap l))
    (hr : Tendsto (fun l : ℕ => ratio l * exp (-((2 * (l : ℝ) + 1) * b))) atTop (𝓝 1))
    (hg : Tendsto (fun l : ℕ => gap l / (2 * frequency l)) atTop (𝓝 1)) :
    Relative (flatTail K b) δ := by
  have ht := hr.div hg one_ne_zero
  rw [div_one] at ht
  refine ⟨_, ht, ?_⟩
  filter_upwards [hm] with l hl
  simp only [flatTail, hl, Pi.div_apply, div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  ring

/-- AdS radius law (49) from the subexponential gap (43) and vacuum transport. -/
theorem ads_rate (hm : Relative (adsTail D S) δ)
    (hp : ∀ᶠ l in atTop, 0 < δ l)
    (hs : Tendsto (fun l : ℕ => log (δ l) / (2 * l)) atTop (𝓝 0)) :
    Tendsto (fun l : ℕ => -log (D l) / (2 * l)) atTop (𝓝 S) := by
  obtain ⟨hn, ht⟩ := transfer_log hm hp hs
  have hh := (frequency_ratio.mul_const S).sub ht
  rw [one_mul, sub_zero] at hh
  apply hh.congr'
  filter_upwards [hn] with l hl
  have hD : D l ≠ 0 := left_ne_zero_of_mul hl
  rw [adsTail, Real.log_mul hD (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Flat radius law (51) from the subexponential gap (43) and mode matching. -/
theorem flat_rate (hm : Relative (flatTail K b) δ)
    (hp : ∀ᶠ l in atTop, 0 < δ l)
    (hs : Tendsto (fun l : ℕ => log (δ l) / (2 * l)) atTop (𝓝 0)) :
    Tendsto (fun l : ℕ => log (K l) / (2 * l)) atTop (𝓝 b) := by
  obtain ⟨hn, ht⟩ := transfer_log hm hp hs
  have hh := ((ht.sub log_frequency).add
    ((tendsto_const_nhds (x := b)).div_atTop double_degree_top)).const_add b
  rw [sub_zero, add_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [hn, eventually_gt_atTop 0] with l hl hpos
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hpos
  have hK : 4 * frequency l * K l ≠ 0 := left_ne_zero_of_mul hl
  rw [flatTail, Real.log_mul hK (Real.exp_pos _).ne',
    Real.log_mul (left_ne_zero_of_mul hK) (right_ne_zero_of_mul hK), Real.log_exp]
  field_simp
  ring

/-- The integral in equation (42) before multiplying by 2ν. -/
def laplace (g : ℝ → ℝ) (b k : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..b, exp (-(k * z)) * g z

variable {g : ℝ → ℝ}

theorem laplace_bounds (hg : IntervalIntegrable g volume 0 b)
    (hn : ∀ z ∈ Icc 0 b, 0 ≤ g z) {η k : ℝ} (hη : 0 < η) (hηb : η ≤ b) (hk : 0 ≤ k) :
    exp (-(k * η)) * (∫ z in (0 : ℝ)..η, g z) ≤ laplace g b k ∧
    laplace g b k ≤ ∫ z in (0 : ℝ)..b, g z := by
  have hb : 0 ≤ b := hη.le.trans hηb
  have sub : uIcc 0 η ⊆ uIcc 0 b := by
    rw [uIcc_of_le hη.le, uIcc_of_le hb]
    exact Icc_subset_Icc_right hηb
  have hi := hg.continuousOn_mul
    (show ContinuousOn (fun z => exp (-(k * z))) (uIcc 0 b) by fun_prop)
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl hη.le hηb _ hi)
    · apply intervalIntegral.integral_mono_on hη.le
        ((hg.mono_set sub).const_mul _) (hi.mono_set sub)
      intro z hz
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz.2 hk)))
        (hn z ⟨hz.1, hz.2.trans hηb⟩)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
      exact mul_nonneg (Real.exp_pos _).le (hn z ⟨hz.1.le, hz.2⟩)
  · apply intervalIntegral.integral_mono_on hb hi hg
    intro z hz
    exact mul_le_of_le_one_left (hn z hz)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk hz.1)))

/-- The integral cannot decay exponentially when the matter reaches the
surface, even without a power law or any lower bound on the density. -/
theorem laplace_rate (hb : 0 < b) (hg : IntervalIntegrable g volume 0 b)
    (hn : ∀ z ∈ Icc 0 b, 0 ≤ g z)
    (hj : ∀ η ∈ Ioc 0 b, 0 < ∫ z in (0 : ℝ)..η, g z) :
    Tendsto (fun l : ℕ => log (laplace g b (2 * frequency l)) / (2 * l)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    let η := min b (-x/2)
    have hη : 0 < η := lt_min hb (by linarith)
    have hηb : η ≤ b := min_le_left _ _
    have hxη : x < -η := by
      have hy : η ≤ -x/2 := min_le_right _ _
      linarith
    have hc := (tendsto_const_nhds (x := log (∫ z in (0 : ℝ)..η, g z))).div_atTop
      double_degree_top
    have hl := (frequency_ratio.mul_const (-η)).add hc
    rw [one_mul, add_zero] at hl
    have hJ := hj η ⟨hη, hηb⟩
    filter_upwards [hl.eventually_const_lt hxη] with l hh
    have hν : 0 ≤ 2 * frequency l := by unfold frequency; positivity
    have lower := (laplace_bounds hg hn hη hηb hν).1
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hJ) lower
    rw [Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp] at hlog
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ 2 * (l : ℝ)))
    convert hh using 1
    ring
  · intro x hx
    have hc := (tendsto_const_nhds (x := log (∫ z in (0 : ℝ)..b, g z))).div_atTop
      double_degree_top
    filter_upwards [hc.eventually_lt_const hx] with l hh
    have hν : 0 ≤ 2 * frequency l := by unfold frequency; positivity
    obtain ⟨lower, upper⟩ := laplace_bounds hg hn hb le_rfl hν
    have pos := (mul_pos (Real.exp_pos _) (hj b ⟨hb, le_rfl⟩)).trans_le lower
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Real.log_le_log pos upper)
      (by positivity)) hh

/-- Equation (43) from the relative asymptotic (42) and matter in every
surface layer. The Riccati estimates that give (42) are a separate step. -/
theorem gap_rate (hb : 0 < b) (hg : IntervalIntegrable g volume 0 b)
    (hn : ∀ z ∈ Icc 0 b, 0 ≤ g z)
    (hj : ∀ η ∈ Ioc 0 b, 0 < ∫ z in (0 : ℝ)..η, g z)
    (hrel : Relative δ (fun l => 2 * frequency l * laplace g b (2 * frequency l))) :
    (∀ᶠ l in atTop, 0 < δ l) ∧
    Tendsto (fun l : ℕ => log (δ l) / (2 * l)) atTop (𝓝 0) := by
  have hν := frequency_top.eventually (eventually_gt_atTop 0)
  have hpos : ∀ᶠ l in atTop, 0 < 2 * frequency l * laplace g b (2 * frequency l) := by
    filter_upwards [hν] with l hl
    have hp : 0 < 2 * frequency l := by positivity
    have low := (laplace_bounds hg hn hb le_rfl hp.le).1
    exact mul_pos hp ((mul_pos (Real.exp_pos _) (hj b ⟨hb, le_rfl⟩)).trans_le low)
  constructor
  · obtain ⟨e, he, heq⟩ := hrel
    filter_upwards [heq, he.eventually_const_lt zero_lt_one, hpos] with l hl h₁ h₂
    exact hl.symm ▸ mul_pos h₂ h₁
  · refine (transfer_log hrel hpos ?_).2
    have ht := (log_frequency.sub
      ((tendsto_const_nhds (x := log 2)).div_atTop double_degree_top)).add
        (laplace_rate hb hg hn hj)
    rw [sub_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [hpos] with l hl
    have hν' := left_ne_zero_of_mul hl.ne'
    rw [Real.log_mul hν' (right_ne_zero_of_mul hl.ne'),
      show 4 * frequency l = 2 * (2 * frequency l) by ring,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hν']
    ring

/-- Minimal inputs from the fluid-side estimate (42). The matter can be
merely integrable and may vanish to infinite order at the surface. -/
def SurfaceEstimate (δ : ℕ → ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (b : ℝ), 0 < b ∧ IntervalIntegrable g volume 0 b ∧
    (∀ z ∈ Icc 0 b, 0 ≤ g z) ∧ (∀ η ∈ Ioc 0 b, 0 < ∫ z in (0 : ℝ)..η, g z) ∧
    Relative δ (fun l => 2 * frequency l * laplace g b (2 * frequency l))

/-- The observable flat radius estimator converges along any degrees tending
to infinity, using (42), (53), (54) and the leading slope difference. -/
theorem flat_recovery {ratio gap : ℕ → ℝ}
    (hM : 0 < M) (hR : 2 * M < R) (hs : SurfaceEstimate δ)
    (hm : ∀ᶠ l in atTop, K l = (1/2 : ℝ) * ratio l * (δ l / gap l))
    (hr : Tendsto (fun l : ℕ => ratio l * exp (-((2 * (l : ℝ) + 1) * flatRate M R)))
      atTop (𝓝 1))
    (hg : Tendsto (fun l : ℕ => gap l / (2 * frequency l)) atTop (𝓝 1))
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => M * (1 + cosh (log (K (d n)) / (2 * d n) + log 2)))
      atTop (𝓝 R) := by
  obtain ⟨g, b, hb, hi, hn, hj, hrel⟩ := hs
  obtain ⟨hpos, hlog⟩ := gap_rate hb hi hn hj hrel
  have ht := (flat_rate (flat_matching hm hr hg) hpos hlog).comp hd
  have hc := (Real.continuous_cosh.tendsto _).comp (ht.add_const (log 2))
  have h := (hc.const_add 1).const_mul M
  rw [flat_inverse hM hR] at h
  exact h

/-- AdS rate (49) along any degrees tending to infinity, and uniqueness of
the physical radius with that rate. Inputs are (42) and exterior transport. -/
theorem ads_recovery {err : ℕ → ℝ} (hM : 0 < M) (ha : 0 < a) (hR : 0 < R)
    (hq : 0 < q M a R) (hs : SurfaceEstimate δ) (he : Tendsto err atTop (𝓝 0))
    (hm : ∀ᶠ l in atTop, D l = δ l * exp (-(2 * frequency l * adsDepth M a R) + err l))
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => -log (D (d n)) / (2 * d n)) atTop (𝓝 (adsDepth M a R)) ∧
    ∀ T : ℝ, 0 < T → 0 < q M a T →
      Tendsto (fun n => -log (D (d n)) / (2 * d n)) atTop (𝓝 (adsDepth M a T)) → R = T := by
  obtain ⟨g, b, hb, hi, hn, hj, hrel⟩ := hs
  obtain ⟨hpos, hlog⟩ := gap_rate hb hi hn hj hrel
  have ht := (ads_rate (ads_matching he hm) hpos hlog).comp hd
  refine ⟨ht, fun T hp hx h => ?_⟩
  exact ads_injective hM ha ⟨hR, hq⟩ ⟨hp, hx⟩ (tendsto_nhds_unique ht h)

/-- The factor left after removing the edge power z^β is w(z).
Only its continuous extension to the first closed fluid layer is used. -/
def scaledEdge (w : ℝ → ℝ) (b β k : ℝ) : ℝ → ℝ :=
  (Ioc 0 (k * b)).indicator (fun u => exp (-u) * u ^ β * w (u / k))

variable {w : ℝ → ℝ}

theorem scale_laplace (hb : 0 < b) (hpow : ∀ z ∈ Ioc 0 b, g z = z ^ β * w z)
    {k : ℝ} (hk : 0 < k) :
    k ^ β * (k * laplace g b k) = ∫ u in Ioi 0, scaledEdge w b β k u := by
  let f := fun u : ℝ => exp (-u) * u ^ β * w (u / k)
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := b) f k
  rw [mul_zero, smul_eq_mul, intervalIntegral.integral_of_le (mul_pos hk hb).le] at he
  rw [scaledEdge, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self, ← he, mul_left_comm, laplace,
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with z
  rw [uIoc_of_le hb.le]
  intro hz
  dsimp [f]
  rw [hpow z hz, Real.mul_rpow hk.le hz.1.le, mul_div_cancel_left₀ z hk.ne']
  ring

theorem edge_kernel_limit (hb : 0 < b) (hβ : 0 ≤ β) (hw : ContinuousOn w (Icc 0 b)) :
    Tendsto (fun k : ℝ => ∫ u in Ioi 0, scaledEdge w b β k u)
      atTop (𝓝 (w 0 * Real.Gamma (1 + β))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hb.le⟩)
  have hpos : 0 < 1 + β := by linarith
  have hi := Real.GammaIntegral_convergent hpos
  have he := Real.Gamma_eq_integral hpos
  rw [add_sub_cancel_left] at hi he
  rw [he, mul_comm, ← MeasureTheory.integral_mul_const]
  have sub : ∀ {k u : ℝ}, 0 < k → u ∈ Ioc 0 (k * b) → u / k ∈ Icc 0 b := by
    intro k u hk hu
    exact ⟨div_nonneg hu.1.le hk.le, (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact hu.2)⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun u => exp (-u) * u ^ β * C)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    unfold scaledEdge
    apply (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
    have hcomp := hw.comp (show ContinuousOn (fun u => u / k) (Ioc 0 (k*b)) by fun_prop)
      (fun _ hu => sub hk hu)
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    exact ((continuousOn_id.neg.rexp).mul
      (continuousOn_id.rpow_const (fun _ _ => Or.inr hβ))).mul hcomp
  · filter_upwards [eventually_gt_atTop 0] with k hk
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    by_cases h : u ∈ Ioc 0 (k * b)
    · rw [scaledEdge, indicator_of_mem h, norm_mul,
        Real.norm_of_nonneg (by positivity : 0 ≤ exp (-u) * u ^ β)]
      exact mul_le_mul_of_nonneg_left (hC _ (sub hk h)) (by positivity)
    · rw [scaledEdge, indicator_of_notMem h, norm_zero]
      positivity
  · exact hi.mul_const C
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have hkb := (tendsto_id (α := ℝ) (x := atTop)).atTop_mul_const hb
    have hu'k : ∀ᶠ k : ℝ in atTop, u ∈ Ioc 0 (k * b) := by
      filter_upwards [hkb.eventually (eventually_ge_atTop u)] with k h using ⟨hu', h⟩
    have hm : Tendsto (fun k : ℝ => u / k) atTop (𝓝[Icc 0 b] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [hu'k, eventually_gt_atTop 0] with k h hk using sub hk h
    have ht := ((hw 0 ⟨le_rfl, hb.le⟩).tendsto.comp hm).const_mul (exp (-u) * u ^ β)
    apply ht.congr'
    filter_upwards [hu'k] with k h
    rw [scaledEdge, indicator_of_mem h]
    rfl

/-- Watson's leading term (47) from the relative Laplace formula (42), for a
continuous leading factor w of the density weight g on the outer fluid layer. -/
theorem finite_edge (hb : 0 < b) (hβ : 0 ≤ β) (hw : ContinuousOn w (Icc 0 b))
    (hpow : ∀ z ∈ Ioc 0 b, g z = z ^ β * w z)
    (hrel : Relative δ (fun l => 2 * frequency l * laplace g b (2 * frequency l))) :
    Tendsto (fun l : ℕ => (2 * frequency l) ^ β * δ l) atTop
      (𝓝 (w 0 * Real.Gamma (1 + β))) := by
  obtain ⟨e, he, heq⟩ := hrel
  have ht := frequency_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hc := ((edge_kernel_limit hb hβ hw).comp ht).mul he
  rw [mul_one] at hc
  apply hc.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0), heq] with l hl hm
  dsimp
  rw [← scale_laplace hb hpow hl, hm, mul_assoc]

/-- Recover the exponent and the coefficient in (47) from either of the
two observable tails in Section IX after the appropriate exterior matching. -/
theorem finite_edge_observables {v c : ℝ} (hb : 0 < b) (hβ : 0 ≤ β)
    (hw : ContinuousOn w (Icc 0 b)) (hw0 : w 0 = 4 * π * R ^ 2 * c / v)
    (hR : 0 < R) (hc : 0 < c) (hv : 0 < v) (hpow : ∀ z ∈ Ioc 0 b, g z = z ^ β * w z)
    (hrel : Relative δ (fun l => 2 * frequency l * laplace g b (2 * frequency l)))
    (hm : Relative F δ) :
    Tendsto (fun l : ℕ => (2 * frequency l) ^ β * F l) atTop
      (𝓝 (4 * π * R ^ 2 * c / v * Real.Gamma (1 + β))) ∧
    Tendsto (fun l : ℕ => -log (F l) / log (2 * frequency l)) atTop (𝓝 β) := by
  have ht := finite_edge hb hβ hw hpow hrel
  rw [hw0] at ht
  exact surface_limits hm (mul_pos (by positivity)
    (Real.Gamma_pos_of_pos (by linarith))) ht

end StellarReconstruction.RadiusLaws
