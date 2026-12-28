import StellarReconstruction.TheoremOne

/-! Sections II–IV. Starting with the regular physical amplitude, smooth
phase equations and one-sided equilibrium traces, construct the positive
decaying solution appearing in the inverse theorem. No central estimate
for the derivative of the tidal field is needed. -/

noncomputable section
namespace StellarReconstruction.TidalMode

open Set Filter Topology Reconstruction BackgroundFlow Inverse StringModel
  Spectral WeylSolution

/-- Monotonicity of Y Y' and decay of Y² rule out a zero, even at the
observation sphere. Only the eventual sign is supplied by the center. -/
theorem positive {Y P f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ∀ z, 0 ≤ z → 0 < f z)
    (cy : ContinuousOn Y (Ici 0)) (cp : ContinuousOn P (Ici 0))
    (dy : ∀ z, 0 < z → HasDerivAt Y (P z) z)
    (dp : ∀ z, 0 < z → HasDerivAt P (k * f z * Y z) z)
    (tail : ∀ᶠ z in atTop, 0 < Y z) (lim : Tendsto Y atTop (𝓝 0)) :
    ∀ z, 0 ≤ z → 0 < Y z := by
  have inc : MonotoneOn (fun z => Y z * P z) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun z => P z * P z + Y z * (k * f z * Y z))
      (convex_Ici 0) (cy.fun_mul cp) ?_ ?_
    · intro z hz
      rw [interior_Ici] at hz
      exact ((dy z hz).fun_mul (dp z hz)).hasDerivWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      nlinarith only [sq_nonneg (P z), mul_nonneg (mul_pos hk (hf z hz.le)).le (sq_nonneg (Y z))]
  intro z hz
  obtain ⟨b, hb, hy⟩ := ((eventually_gt_atTop z).and tail).exists
  by_contra! h
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hb.le
    (cy.mono (fun _ hx => hz.trans hx.1)) (show (0 : ℝ) ∈ Icc (Y z) (Y b) from ⟨h, hy.le⟩)
  have ha0 := hz.trans ha.1
  have mono : MonotoneOn (fun x => Y x ^ 2) (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => (↑(2 : ℕ) : ℝ) * Y x ^ (2 - 1 : ℕ) * P x)
      (convex_Ici a) ((cy.pow 2).mono (Ici_subset_Ici.mpr ha0)) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact ((dy x (ha0.trans_lt hx)).fun_pow 2).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      have hh := inc (mem_Ici.mpr ha0) (ha0.trans hx.le) hx.le
      simp only [he, zero_mul] at hh
      norm_num
      linarith
  have ht := lim.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  obtain ⟨c, hc, hc'⟩ := ((eventually_ge_atTop b).and
    (ht.eventually_lt_const (pow_pos hy 2))).exists
  exact hc'.not_ge (mono ha.2 (ha.2.trans hc) hc)

/-- Radial functions are evaluated in the outward variable s, which is
itself a function of the inward string coordinate. -/
structure Mode where
  s : ℝ → ℝ
  ρ : ℝ → ℝ
  v : ℝ → ℝ
  A : ℝ → ℝ
  F : ℝ → ℝ
  U : ℝ → ℝ
  H : ℝ → ℝ
  J : ℝ → ℝ

def field (u : Mode) (z : ℝ) :=
  amplitude (u.ρ (u.s z)) (u.v (u.s z)) (u.H (u.s z))

def inward (u : Mode) (z : ℝ) :=
  -flux (u.v (u.s z)) (u.A (u.s z)) (u.F (u.s z)) (u.H (u.s z)) (u.J (u.s z))

/-- The assigned values of F and J at a jump are their outer traces
(smaller string coordinate). The inner traces enter through the jump law. -/
def Jump (u : Mode) (z : ℝ) : Prop :=
  ContinuousAt (u.H ∘ u.s) z ∧ ContinuousAt (u.ρ ∘ u.s) z ∧
  ContinuousAt (u.v ∘ u.s) z ∧ ContinuousAt (u.A ∘ u.s) z ∧
  ContinuousWithinAt (u.F ∘ u.s) (Iic z) z ∧ ContinuousWithinAt (u.J ∘ u.s) (Iic z) z ∧
  ∃ Fi Ji, Tendsto (u.F ∘ u.s) (𝓝[>] z) (𝓝 Fi) ∧ Tendsto (u.J ∘ u.s) (𝓝[>] z) (𝓝 Ji) ∧
    u.J (u.s z) - Ji = u.H (u.s z) * (u.F (u.s z) - Fi) / u.v (u.s z)

variable {u : Mode} {z : ℝ}

theorem continuous_jump (j : Jump u z) (hv : 0 < u.v (u.s z)) :
    ContinuousAt (field u) z ∧ ContinuousAt (inward u) z := by
  obtain ⟨ch, cr, cv, ca, cf, cj, Fi, Ji, tf, tj, law⟩ := j
  refine ⟨(ch.mul cr).div cv hv.ne', continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩⟩
  · exact ((cv.continuousWithinAt.mul cj).sub (ch.continuousWithinAt.mul
      (cf.sub ((continuousWithinAt_const.mul ca.continuousWithinAt).mul
        cv.continuousWithinAt)))).neg
  · rw [show Ici z = insert z (Ioi z) by ext y; simp [le_iff_eq_or_lt], continuousWithinAt_insert_self]
    have tv := cv.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z))
    have th := ch.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z))
    have ta := ca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z))
    have e := interface_flux (A := u.A (u.s z)) hv rfl law
    unfold ContinuousWithinAt
    rw [show inward u z = -flux (u.v (u.s z)) (u.A (u.s z)) Fi (u.H (u.s z)) Ji by
      unfold inward; rw [e]]
    exact ((tv.mul tj).sub (th.mul (tf.sub ((ta.const_mul 2).mul tv)))).neg

/-- The Regge–Wheeler equation (9) in a smooth phase, using
F = E + 3P + 3d and U = (εₚ + 3)(E + P). -/
def Smooth (u : Mode) (k z : ℝ) : Prop :=
  let s := u.s z
  HasDerivAt u.s (-(u.v s ^ 2)) z ∧
  HasDerivAt u.ρ (u.A s) s ∧
  HasDerivAt u.v ((u.F s - u.A s * u.v s) / u.ρ s) s ∧
  HasDerivAt u.A ((u.A s ^ 2 - 1 - 2 * u.v s ^ 2) / u.ρ s) s ∧
  HasDerivAt u.F ((2 * (u.A s - u.v s) * u.F s - u.U s * u.v s) / u.ρ s) s ∧
  HasDerivAt u.H (u.J s / u.ρ s) s ∧
  HasDerivAt u.J ((-u.A s * u.J s -
    (2 * u.F s + u.U s - 4 * u.v s ^ 2 - 2 - k) * u.H s) / u.ρ s) s

structure Physical (x : Profile) (τ : ℝ → ℝ) (l : ℕ) (u : Mode) : Prop where
  scale : ∀ z, 0 ≤ z → u.ρ (u.s z) = x.r (τ z) * x.N (τ z)
  gravity : ∀ z, 0 ≤ z → u.v (u.s z) = x.v (τ z)
  phases : ∃ S : Set ℝ, S.Finite ∧ 0 ∉ S ∧ (∀ z ∈ S, Jump u z) ∧
    ∀ z, 0 ≤ z → z ∉ S → Smooth u (eigenvalue l) z
  center : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun z => u.H (u.s z) / x.r (τ z) ^ l) atTop (𝓝 c)

variable {a N₀ γ : ℝ} {x : Profile} {τ E : ℝ → ℝ} {S : Set ℝ} {l : ℕ}

theorem smooth_system (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (act : ∀ t, 0 ≤ t → 0 < x.m t ∨ 0 < x.p t)
    (m : Physical x τ l u) (hz : 0 ≤ z) (hs : Smooth u (eigenvalue l) z) :
    HasDerivAt (field u) (inward u z) z ∧
    HasDerivAt (inward u) (eigenvalue l * density x τ z * field u z) z := by
  obtain ⟨ds, dr, dv, da, df, dh, dj⟩ := hs
  have ht := c.nonneg z hz
  have hr : 0 < u.ρ (u.s z) := (m.scale z hz).symm ▸ mul_pos (h.radius _ ht) (h.lapse _ ht)
  have hv : 0 < u.v (u.s z) := (m.gravity z hz).symm ▸ slope_pos h _ ht (act _ ht)
  obtain ⟨dx, dp⟩ := phase_reduction hr hv dr dv da df dh dj
  unfold density
  rw [← m.scale z hz, ← m.gravity z hz]
  exact inward_system (X := fun t => amplitude (u.ρ t) (u.v t) (u.H t))
    (P := fun t => flux (u.v t) (u.A t) (u.F t) (u.H t) (u.J t)) hv ds dx dp

theorem global_system (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (act : ∀ t, 0 ≤ t → 0 < x.m t ∨ 0 < x.p t)
    (m : Physical x τ l u) :
    ContinuousOn (field u) (Ici 0) ∧ ContinuousOn (inward u) (Ici 0) ∧
    (∀ z, 0 ≤ z → HasDerivAt (field u) (inward u z) z) ∧
    ∀ z, 0 ≤ z → HasDerivAt (inward u) (eigenvalue l * density x τ z * field u z) z := by
  obtain ⟨I, hi, h0, hj, hs⟩ := m.phases
  have reg := fun z hz hn => smooth_system h c act m hz (hs z hz hn)
  have cc : ∀ z, 0 ≤ z → ContinuousAt (field u) z ∧ ContinuousAt (inward u) z := by
    intro z hz
    by_cases hz' : z ∈ I
    · apply continuous_jump (hj z hz')
      rw [m.gravity z hz]
      exact slope_pos h _ (c.nonneg z hz) (act _ (c.nonneg z hz))
    exact ⟨(reg z hz hz').1.continuousAt, (reg z hz hz').2.continuousAt⟩
  have cy : ContinuousOn (field u) (Ici 0) := fun z hz => (cc z hz).1.continuousWithinAt
  have cp : ContinuousOn (inward u) (Ici 0) := fun z hz => (cc z hz).2.continuousWithinAt
  exact ⟨cy, cp, through_interfaces hi h0 cy cp (fun z hz hn => (reg z hz hn).1),
    through_interfaces hi h0 cp ((continuousOn_const.mul (density_cont h c)).mul cy)
      (fun z hz hn => (reg z hz hn).2)⟩

theorem radius_zero (h : Phases a x E S) (c : Coordinate x τ N₀ γ) :
    Tendsto (fun z => x.r (τ z)) atTop (𝓝 0) := by
  have hn := c.lapse
  have hg := c.coefficient
  have ht : Tendsto (fun z => (x.r (τ z) ^ 3)⁻¹) atTop atTop := by
    refine ((inverse_cube h c).pos_mul_atTop (by positivity) tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact div_mul_cancel₀ _ hz.ne'
  have cube : Tendsto (fun z => x.r (τ z) ^ 3) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_inv] using tendsto_inv_atTop_zero.comp ht
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact hb.trans (h.radius _ (c.nonneg z hz))
  intro b hb
  filter_upwards [cube.eventually_lt_const (pow_pos hb 3),
    eventually_ge_atTop (0 : ℝ)] with z hz hz'
  exact (pow_lt_pow_iff_left₀ (h.radius _ (c.nonneg z hz')).le hb.le (by decide : 3 ≠ 0)).mp hz

/-- Last asymptotic in (22) with the string coordinate tending to infinity. -/
theorem center_power (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (hl : 2 ≤ l) (m : Physical x τ l u) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun z : ℝ => field u z * z ^ (((l : ℝ) - 1) / 3))
      atTop (𝓝 C) := by
  obtain ⟨b, hb, ht⟩ := m.center
  have hn := c.lapse
  have hg := c.coefficient
  have hlm := (ht.mul c.lapse_limit).div c.slope_limit hg.ne'
  have he : ∀ᶠ z in atTop, u.H (u.s z) / x.r (τ z) ^ l * x.N (τ z) /
      (x.v (τ z) / x.r (τ z) ^ 2) * x.r (τ z) ^ (l - 1) = field u z := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have hr := h.radius _ (c.nonneg z hz)
    have hpow : x.r (τ z) ^ l = x.r (τ z) ^ (l - 1) * x.r (τ z) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)]
    unfold field amplitude
    rw [m.scale z hz, m.gravity z hz, hpow]
    field_simp
  have hi : Tendsto (fun z => z * x.r (τ z) ^ 3) atTop (𝓝 (3 * γ ^ 2 / N₀)⁻¹) := by
    simpa only [inv_div, div_inv_eq_mul] using (inverse_cube h c).inv₀ (by positivity)
  have hc := hlm.mul (hi.rpow_const (p := ((l : ℝ) - 1) / 3) (Or.inl (by positivity)))
  refine ⟨b * N₀ / γ * (3 * γ ^ 2 / N₀)⁻¹ ^ (((l : ℝ) - 1) / 3), by positivity, ?_⟩
  apply hc.congr'
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with z h1 hz
  have hr := h.radius _ (c.nonneg z hz.le)
  rw [← h1, Real.mul_rpow hz.le (pow_pos hr 3).le, ← Real.rpow_natCast_mul hr.le,
    show (↑(3 : ℕ) : ℝ) * (((l : ℝ) - 1) / 3) = ↑(l - 1 : ℕ) by
      rw [Nat.cast_sub (by omega : 1 ≤ l)]
      norm_num
      ring, Real.rpow_natCast, mul_comm (z ^ (((l : ℝ) - 1) / 3)), ← mul_assoc]
  rfl

theorem regular_center (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (hl : 2 ≤ l) (m : Physical x τ l u) :
    (∀ᶠ z in atTop, 0 < field u z) ∧ Tendsto (field u) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := center_power h c hl m
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hν : 0 < ((l : ℝ) - 1) / 3 := by linarith
  constructor
  · filter_upwards [hc.eventually_const_lt hC, eventually_gt_atTop (0 : ℝ)] with z hp hz
    exact pos_of_mul_pos_left hp (Real.rpow_pos_of_pos hz _).le
  apply (hc.div_atTop (tendsto_rpow_atTop hν)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hz _).ne'

theorem decaying (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (act : ∀ t, 0 ≤ t → 0 < x.m t ∨ 0 < x.p t)
    (hl : 2 ≤ l) (m : Physical x τ l u) :
    Decaying (density x τ) (eigenvalue l) (field u) (inward u) := by
  obtain ⟨cy, cp, dy, dp⟩ := global_system h c act m
  obtain ⟨tail, lim⟩ := regular_center h c hl m
  have hf : ∀ z, 0 ≤ z → 0 < density x τ z := by
    intro z hz
    have ht := c.nonneg z hz
    exact div_pos (pow_pos (slope_pos h _ ht (act _ ht)) 4)
      (pow_pos (mul_pos (h.radius _ ht) (h.lapse _ ht)) 2)
  refine ⟨cy, cp, fun z hz => dy z hz.le, fun z hz => dp z hz.le, ?_, lim⟩
  exact positive (eigenvalue_pos hl) hf cy cp (fun z hz => dy z hz.le)
    (fun z hz => dp z hz.le) tail lim

theorem depth_radius_zero (h : Phases a x E S) (c : Coordinate x τ N₀ γ) :
    Tendsto x.r atTop (𝓝 0) := by
  have mono := (Areal.radius_decreasing (background h)).antitoneOn
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hb.trans (h.radius _ ht)
  intro b hb
  obtain ⟨z, hz, hz'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((radius_zero h c).eventually_lt_const hb)).exists
  have ht := c.nonneg z hz
  filter_upwards [eventually_ge_atTop (τ z)] with t ht'
  exact (mono ht (ht.trans ht') ht').trans_lt hz'

/-- Input exterior columns as in Eqs. (16) and (19). The scale of each
regular physical mode may depend on the star and the angular degree. -/
def Observed (x : Profile) (τ : ℝ → ℝ) (l : ℕ) (B : Basis) (d : ℝ) : Prop :=
  ∃ u : Mode, Physical x τ l u ∧ ∃ c : ℝ, field u 0 = c * (B.x₁ + d * B.x₂) ∧
    -inward u 0 = c * (B.p₁ + d * B.p₂)

theorem matches_data (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (act : ∀ t, 0 ≤ t → 0 < x.m t ∨ 0 < x.p t)
    (hl : 2 ≤ l) {B : Basis} {d : ℝ} (m : Observed x τ l B d) :
    Matches (density x τ) (eigenvalue l) B d := by
  obtain ⟨u, hm, k, hk⟩ := m
  exact ⟨_, _, k, decaying h c act hl hm, hk⟩

end StellarReconstruction.TidalMode
