import StellarReconstruction.RadiusLaws
import StellarReconstruction.SlopeBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Section VIII. Derivation of the AdS matching error from the logarithmic
identity (44) and a positive common exterior Riccati flow. -/

noncomputable section
namespace StellarReconstruction.AdSTransport

open Set Filter MeasureTheory Attenuation SlopeBound RadiusLaws Sampling Topology

variable {a b d ν C : ℝ} {K y y₁ y₂ : ℝ → ℝ}

/-- The endpoint logarithm varies by O(1/ν) when the two endpoint values lie
within C of ν. -/
theorem log_variation {r t : ℝ} (hν : 0 < ν) (hr : 0 < r) (ht : 0 < t)
    (hlarge : 2 * C ≤ ν) (er : |r - ν| ≤ C) (et : |t - ν| ≤ C) :
    |Real.log r - Real.log t| ≤ 4 * C / ν := by
  have hh {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
      (ex : |x - ν| ≤ C) (ez : |z - ν| ≤ C) :
      Real.log x - Real.log z ≤ 4 * C / ν := by
    rw [← Real.log_div hx.ne' hz.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hx hz)).trans
    rw [div_sub_one hz.ne', div_le_div_iff₀ hz hν]
    have hc := (abs_nonneg _).trans ex
    have hu : x - z ≤ 2 * C := by linarith [(abs_le.mp ex).2, (abs_le.mp ez).1]
    have hl : ν ≤ 2 * z := by linarith [(abs_le.mp ez).1]
    nlinarith [mul_le_mul_of_nonneg_right hu hν.le, mul_le_mul_of_nonneg_left hl hc]
  exact abs_sub_le_iff.mpr ⟨hh hr ht er et, hh ht hr et er⟩

theorem log_ac (hy : AbsolutelyContinuousOnInterval y a b)
    (hp : ∀ z ∈ uIcc a b, 0 < y z) :
    AbsolutelyContinuousOnInterval (fun z => Real.log (y z)) a b := by
  have hd : ContDiffOn ℝ 1 Real.log (Ioi 0) :=
    contDiffOn_id.log (fun _ hz => (mem_Ioi.mp hz).ne')
  have sub : y '' uIcc a b ⊆ Ioi 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hp z hz
  have hc := isCompact_uIcc.image_of_continuousOn hy.continuousOn
  obtain ⟨_, hl⟩ := ((hd.locallyLipschitzOn (convex_Ioi 0)).mono sub)
    |>.exists_lipschitzOnWith_of_compact hc
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hy

/-- Integrated version of (44), for any subinterval on which |y−ν| ≤ C. -/
theorem integrated_slope (hν : 0 < ν) (hab : a ≤ b) (hlarge : 2 * C ≤ ν)
    (hy : Riccati K (ν ^ 2) a b y) (hp : ∀ z ∈ uIcc a b, 0 < y z)
    (hu : ∀ z ∈ uIcc a b, |y z - ν| ≤ C) :
    |(∫ z in a..b, y z + y z - K z) - 2 * ν * (b - a)| ≤
      (4 * C + 2 * C ^ 2 * (b - a)) / ν := by
  have hk := coefficient_integrable hy hp
  have hi := rate_integrable hk hy hy
  have hl := log_ac hy.ac hp
  have hi' := (hi.sub (intervalIntegrable_const (c := 2 * ν))).sub hl.intervalIntegrable_deriv
  have hmaj : ∀ᵐ z, z ∈ uIcc a b →
      |y z + y z - K z - 2 * ν - deriv (fun x => Real.log (y x)) z| ≤ 2 * C ^ 2 / ν := by
    filter_upwards [hy.ode] with z h
    intro hz
    have hpos := hp z hz
    have he : y z + y z - K z - 2 * ν - deriv (fun x => Real.log (y x)) z =
        (y z - ν) ^ 2 / y z := by
      rw [((h hz).log hpos.ne').deriv]
      field_simp
      ring
    rw [he, abs_of_nonneg (by positivity), div_le_div_iff₀ hpos hν]
    have hs : (y z - ν) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu z hz) 2
    have hh : ν ≤ 2 * y z := by linarith [(abs_le.mp (hu z hz)).1]
    nlinarith [mul_le_mul_of_nonneg_right hs hν.le, mul_le_mul_of_nonneg_left hh (sq_nonneg C)]
  rw [uIcc_of_le hab] at hmaj
  have hbound := intervalIntegral.integral_mono_ae_restrict hab hi'.abs
    (intervalIntegrable_const (c := 2 * C ^ 2 / ν))
    ((ae_restrict_iff' measurableSet_Icc).mpr hmaj)
  have he := (intervalIntegral.abs_integral_le_integral_abs hab).trans hbound
  rw [intervalIntegral.integral_sub (hi.sub intervalIntegrable_const)
    hl.intervalIntegrable_deriv, intervalIntegral.integral_sub hi intervalIntegrable_const,
    hl.integral_deriv_eq_sub, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, mul_comm (b - a) (2 * ν)] at he
  have hlog := log_variation hν (hp b right_mem_uIcc) (hp a left_mem_uIcc) hlarge
    (hu b right_mem_uIcc) (hu a left_mem_uIcc)
  have htri := abs_sub_le ((∫ z in a..b, y z + y z - K z) - 2 * ν * (b - a))
    (Real.log (y b) - Real.log (y a)) 0
  rw [sub_zero, sub_zero] at htri
  refine htri.trans ((add_le_add he hlog).trans ?_)
  exact le_of_eq (by ring)

/-- The error in the exponent of the gap transported to a from b. -/
def error (K y₁ y₂ : ℝ → ℝ) (ν a b : ℝ) : ℝ :=
  2 * ν * (b - a) - ∫ z in a..b, y₁ z + y₂ z - K z

theorem error_bound (hν : 0 < ν) (hab : a ≤ b) (hlarge : 2 * C ≤ ν)
    (h₁ : Riccati K (ν ^ 2) a b y₁) (h₂ : Riccati K (ν ^ 2) a b y₂)
    (hp : ∀ z ∈ uIcc a b, 0 < y₁ z ∧ 0 < y₂ z)
    (hu : ∀ z ∈ uIcc a b, |y₁ z - ν| ≤ C ∧ |y₂ z - ν| ≤ C) :
    |error K y₁ y₂ ν a b| ≤ (4 * C + 2 * C ^ 2 * (b - a)) / ν := by
  have he := integrated_slope hν hab hlarge h₁ (fun z hz => (hp z hz).1)
    (fun z hz => (hu z hz).1)
  have hf := integrated_slope hν hab hlarge h₂ (fun z hz => (hp z hz).2)
    (fun z hz => (hu z hz).2)
  have hK := coefficient_integrable h₁ (fun z hz => (hp z hz).1)
  have h₁i := h₁.ac.continuousOn.intervalIntegrable (μ := volume)
  have h₂i := h₂.ac.continuousOn.intervalIntegrable (μ := volume)
  rw [intervalIntegral.integral_sub (h₁i.add h₁i) hK, intervalIntegral.integral_add h₁i h₁i] at he
  rw [intervalIntegral.integral_sub (h₂i.add h₂i) hK, intervalIntegral.integral_add h₂i h₂i] at hf
  rw [error, intervalIntegral.integral_sub (h₁i.add h₂i) hK, intervalIntegral.integral_add h₁i h₂i]
  rw [abs_le] at he hf ⊢
  constructor <;> linarith

variable {Y₁ Y₂ : ℕ → ℝ → ℝ}

/-- The error in the exponent tends to zero without assumptions about an
asymptotic expansion for K or the two slopes. -/
theorem error_tendsto (hab : a ≤ b)
    (hs : ∀ᶠ l in atTop,
      Riccati K (frequency l ^ 2) a b (Y₁ l) ∧ Riccati K (frequency l ^ 2) a b (Y₂ l) ∧
      (∀ z ∈ Icc a b, 0 < Y₁ l z ∧ 0 < Y₂ l z) ∧
      (∀ z ∈ Icc a b, |Y₁ l z - frequency l| ≤ C ∧ |Y₂ l z - frequency l| ≤ C)) :
    Tendsto (fun l => error K (Y₁ l) (Y₂ l) (frequency l) a b) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := 4 * C + 2 * C ^ 2 * (b - a))).div_atTop frequency_top
  have hbound : ∀ᶠ l in atTop, |error K (Y₁ l) (Y₂ l) (frequency l) a b| ≤
      (4 * C + 2 * C ^ 2 * (b - a)) / frequency l := by
    filter_upwards [hs, frequency_top.eventually (eventually_gt_atTop 0),
      frequency_top.eventually (eventually_ge_atTop (2 * C))] with l hl hν hx
    obtain ⟨h₁,h₂,hp,hu⟩ := hl
    rw [← uIcc_of_le hab] at hp hu
    exact error_bound hν hab hx h₁ h₂ hp hu
  have ht' := ht.neg
  rw [neg_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' ht
  · exact hbound.mono fun _ h => (abs_le.mp h).1
  · exact hbound.mono fun _ h => (abs_le.mp h).2

/-- The signed gap transported through the common AdS exterior has exactly
the relative normalization in Section IX, even when the gap vanishes. -/
theorem relative_tail (hab : a ≤ b)
    (hs : ∀ᶠ l in atTop,
      Riccati K (frequency l ^ 2) a b (Y₁ l) ∧ Riccati K (frequency l ^ 2) a b (Y₂ l) ∧
      (∀ z ∈ Icc a b, 0 < Y₁ l z ∧ 0 < Y₂ l z) ∧
      (∀ z ∈ Icc a b, |Y₁ l z - frequency l| ≤ C ∧ |Y₂ l z - frequency l| ≤ C)) :
    Relative (adsTail (fun l => Y₁ l a - Y₂ l a) (b - a)) (fun l => Y₁ l b - Y₂ l b) := by
  apply ads_matching (error_tendsto hab hs)
  filter_upwards [hs] with l hl
  obtain ⟨h₁,h₂,hp,_⟩ := hl
  rw [← uIcc_of_le hab] at hp
  have hk := coefficient_integrable h₁ (fun z hz => (hp z hz).1)
  rw [transport hk h₁ h₂, error, sub_eq_add_neg (2 * frequency l * (b - a)),
    neg_add_cancel_left, mul_comm]

/-- The uniform slope estimates used above follow from positive AC Riccati
solutions on a slightly longer interval. The two coefficients K,L may differ
in the inner margins (b,d], including a jump just inside the surface. -/
theorem relative_from_layer {L : ℝ → ℝ} (hab : a ≤ b) (hbd : b < d) (hc : 0 ≤ C)
    (hk : ∀ᵐ z, z ∈ Icc a d → |K z| ≤ C ∧ |L z| ≤ C)
    (heq : ∀ᵐ z, z ∈ Icc a b → K z = L z)
    (hs : ∀ᶠ l in atTop,
      Riccati K (frequency l ^ 2) a d (Y₁ l) ∧ Riccati L (frequency l ^ 2) a d (Y₂ l) ∧
      (∀ z ∈ Icc a d, 0 < Y₁ l z ∧ 0 < Y₂ l z)) :
    Relative (adsTail (fun l => Y₁ l a - Y₂ l a) (b - a)) (fun l => Y₁ l b - Y₂ l b) := by
  apply relative_tail (K := K) (C := C + 2 / (d - b)) hab
  filter_upwards [hs, frequency_top.eventually (eventually_gt_atTop 0),
    frequency_top.eventually (eventually_ge_atTop (C + 2 / (d - b)))] with l hl hν hx
  obtain ⟨h₁,h₂,hp⟩ := hl
  obtain ⟨u,v⟩ := common_layer hab hbd h₁ h₂ heq
  have hlarge : C + 2 / (d - b) ≤ 2 * frequency l := by linarith
  have hY₁ := uniform hν hc hbd hlarge h₁ (fun z hz => (hp z hz).1)
    (hk.mono fun _ h hz => (h hz).1)
  have hY₂ := uniform hν hc hbd hlarge h₂ (fun z hz => (hp z hz).2)
    (hk.mono fun _ h hz => (h hz).2)
  exact ⟨u, v, fun z hz => hp z (Icc_subset_Icc_right hbd.le hz),
    fun z hz => ⟨hY₁ z hz, hY₂ z hz⟩⟩

/-- AdS radius identification along diverging multipoles using the relative
Laplace estimate (42) at the common surface. No exterior asymptotic or slope
bound is assumed. The interval length b−a is the optical depth (48). -/
theorem radius_by_layer {M α R : ℝ} {L : ℝ → ℝ}
    (hM : 0 < M) (hα : 0 < α) (hR : 0 < R) (hq : 0 < q M α R)
    (hlen : b - a = adsDepth M α R)
    (hab : a ≤ b) (hbd : b < d) (hc : 0 ≤ C)
    (hk : ∀ᵐ z, z ∈ Icc a d → |K z| ≤ C ∧ |L z| ≤ C)
    (heq : ∀ᵐ z, z ∈ Icc a b → K z = L z)
    (hs : ∀ᶠ l in atTop,
      Riccati K (frequency l ^ 2) a d (Y₁ l) ∧ Riccati L (frequency l ^ 2) a d (Y₂ l) ∧
      (∀ z ∈ Icc a d, 0 < Y₁ l z ∧ 0 < Y₂ l z))
    (hgap : SurfaceEstimate (fun l => Y₁ l b - Y₂ l b))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => -Real.log (Y₁ (m n) a - Y₂ (m n) a) / (2 * m n)) atTop
      (𝓝 (adsDepth M α R)) ∧
    ∀ T : ℝ, 0 < T → 0 < q M α T →
      Tendsto (fun n => -Real.log (Y₁ (m n) a - Y₂ (m n) a) / (2 * m n)) atTop
        (𝓝 (adsDepth M α T)) → R = T := by
  have hr := relative_from_layer hab hbd hc hk heq hs
  rw [hlen] at hr
  obtain ⟨g, t, ht, hi, hn, hj, hrel⟩ := hgap
  obtain ⟨hp, hlog⟩ := gap_rate ht hi hn hj hrel
  have he := (ads_rate hr hp hlog).comp hm
  refine ⟨he, fun T hp' hx h => ?_⟩
  exact ads_injective hM hα ⟨hR, hq⟩ ⟨hp', hx⟩ (tendsto_nhds_unique he h)

end StellarReconstruction.AdSTransport
