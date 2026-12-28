import StellarReconstruction.ExteriorOrder

/-! Section VI. Start the comparison at the regular center and pass through
the surface without assuming a positive tidal gap at any finite sphere. -/

noncomputable section
namespace StellarReconstruction.TheoremTwo

open Set Filter Topology Comparison ExteriorOrder

variable {lam b R : ℝ} {s : ℝ → Sphere} {T : ℝ → ℝ}

/-- The center limits use x = log r. The stellar slope y has a finite
limit, w/r tends to zero and the central pressure is positive. -/
structure Interior (s : ℝ → Sphere) (T : ℝ → ℝ) (lam b : ℝ) : Prop where
  angular : 0 < lam
  matched : ∀ x < b, (s x).Matched lam
  bound : ∀ x < b, 1 ≤ (s x).y
  pressure : ∃ c : ℝ, 0 < c ∧ Tendsto (fun x => (s x).P / Real.exp x ^ 2) atBot (𝓝 c)
  gravity : Tendsto (fun x => (s x).w / Real.exp x) atBot (𝓝 0)
  regular : ∃ (y : ℝ → ℝ) (c : ℝ), Tendsto y atBot (𝓝 c) ∧
    ∀ x < b, T x = (s x).w ^ 2 * y x
  trial : ContinuousOn (fun x => (s x).U) (Iic b)
  star : ContinuousOn T (Iic b)
  coeff : ContinuousOn (fun x => (s x).coeff (T x)) (Iic b)
  dU : ∀ x < b, HasDerivAt (fun t => (s t).U) ((s x).trialRate lam) x
  dT : ∀ x < b, HasDerivAt T ((s x).starRate lam (T x)) x

theorem center_gap (h : Interior s T lam b) : ∀ᶠ x in atBot, T x < (s x).U := by
  obtain ⟨y, cy, hy, he⟩ := h.regular
  obtain ⟨p, hp, hP⟩ := h.pressure
  have ht : Tendsto (fun x => T x / Real.exp x ^ 2) atBot (𝓝 0) := by
    have hu := (h.gravity.pow 2).mul hy
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at hu
    apply hu.congr'
    filter_upwards [eventually_lt_atBot b] with x hx
    rw [he x hx, div_pow]
    ring
  filter_upwards [eventually_lt_atBot b, ht.eventually_lt_const hp,
    hP.eventually_const_lt (show p / 2 < p by linarith)] with x hx h1 h2
  have h3 : T x < 2 * (s x).P := by
    have hlt : T x / Real.exp x ^ 2 < 2 * (s x).P / Real.exp x ^ 2 := by
      rw [mul_div_assoc]; linarith
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < Real.exp x ^ 2)).mp hlt
  apply h3.trans_le
  unfold Sphere.U
  apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (h.bound x hx))
  linarith [(h.matched x hx).constraint, sq_nonneg (s x).w]

theorem surface_gap (h : Interior s T lam b) : T b < (s b).U := by
  obtain ⟨a, hab, h0⟩ := ((eventually_lt_atBot b).and (center_gap h)).exists
  exact strict_surface h.angular hab (fun x hx => h.matched x hx.2)
    (h.trial.mono Icc_subset_Iic_self) (h.star.mono Icc_subset_Iic_self)
    (h.coeff.mono Icc_subset_Iic_self) (fun x hx => h.dU x hx.2)
    (fun x hx => h.dT x hx.2) h0.le

theorem order {v ρ X P Y Q : ℝ → ℝ} (h : Interior s T lam b)
    (hρ : ∀ r, R ≤ r → 0 < ρ r)
    (hb : Branch v ρ lam R X P) (hs : Branch v ρ lam R Y Q)
    (traceB : (s b).U = ρ R * P R / X R) (traceS : T b = ρ R * Q R / Y R) :
    Ordered v ρ lam R X P Y Q := by
  apply from_surface h.angular hρ hb hs
  rw [← traceB, ← traceS]
  exact surface_gap h

end StellarReconstruction.TheoremTwo
