import StellarReconstruction.Radii

/-! Section VIII B, the leading normalized associated Legendre ratio.
Write x = cosh z and D = 2ℓ+1. For the growing and decaying modes H take
u = √(sinh z) H(cosh z) exp(∓ D (z-log 2)/2). The equation becomes
u'' ± D u' = V u. Only fixed-degree data are imposed at the endpoints.
The proof gives a relative error bound 14/(D z) at every z > 0. -/

noncomputable section
namespace StellarReconstruction.Legendre

open Set Filter Topology Real RadiusLaws

def potential (z : ℝ) : ℝ := (15 / 4) / sinh z ^ 2

structure Mode (d : ℝ) (u v : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < u x
  du : ∀ x, 0 < x → HasDerivAt u (v x) x
  dv : ∀ x, 0 < x → HasDerivAt v (potential x * u x - d * v x) x
  amplitude : Tendsto u atTop (𝓝 1)
  slope : Tendsto v atTop (𝓝 0)

variable {u v w t : ℝ → ℝ} {a d B : ℝ}

theorem potential_bound (ha : 0 < a) : potential a ≤ 4 / a ^ 2 := by
  obtain ⟨x, _, e⟩ := exists_hasDerivAt_eq_slope sinh cosh ha
    continuous_sinh.continuousOn (fun x _ => hasDerivAt_sinh x)
  rw [sinh_zero, sub_zero, sub_zero] at e
  have hh := one_le_cosh x
  rw [e, le_div_iff₀ ha, one_mul] at hh
  exact div_le_div₀ (by norm_num) (by norm_num : (15:ℝ) / 4 ≤ 4)
    (by positivity) (pow_le_pow_left₀ ha.le hh 2)

theorem weighted (h : Mode d u v) : MonotoneOn (fun x => exp (d*x) * v x) (Ioi 0) := by
  have der : ∀ x, 0 < x → HasDerivAt (fun z => exp (d*z) * v z)
      (exp (d*x) * (potential x * u x)) x := by
    intro x hx
    convert (((hasDerivAt_id' x).const_mul d).exp.mul (h.dv x hx)) using 1
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => exp (d*x) * (potential x * u x)) (convex_Ioi _)
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have := h.pos x (interior_subset hx)
  unfold potential
  positivity

/-- A terminal flux bound. The correction 4B/x dominates the remaining
potential integral when the amplitude is bounded by B beyond x. -/
theorem flux (h : Mode d u v) (ha : 0 < a) (hb : ∀ x, a ≤ x → u x ≤ B) :
    d ≤ v a + d * u a + 4 * B / a := by
  let F := fun x => v x + d * u x + 4 * B / x
  have der : ∀ x, a ≤ x → HasDerivAt F (potential x * u x - 4 * B / x ^ 2) x := by
    intro x hx
    have hp := ha.trans_le hx
    convert (((h.dv x hp).add ((h.du x hp).const_mul d)).add
      ((hasDerivAt_const x (4 * B)).fun_div (hasDerivAt_id' x) hp.ne')) using 1
    ring
  have anti : AntitoneOn F (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => potential x * u x - 4 * B / x ^ 2) (convex_Ici _)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : a ≤ x := interior_subset hx
    have hp := ha.trans_le hx'
    rw [sub_nonpos, mul_div_right_comm]
    exact mul_le_mul (potential_bound hp) (hb x hx') (h.pos x hp).le (by positivity)
  have lim : Tendsto F atTop (𝓝 d) := by
    simpa [F] using (h.slope.add (h.amplitude.const_mul d)).add
      ((tendsto_const_nhds (x := 4 * B)).div_atTop (tendsto_id (x := atTop)))
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop a] with x hx
  exact anti (mem_Ici.mpr le_rfl) hx hx

theorem growing (h : Mode d u v) (hv : Tendsto v (𝓝[>] 0) (𝓝 0)) :
    MonotoneOn u (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Ioi _)
    (fun x hx => (h.du x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h.du x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  have ht : Tendsto (fun z => exp (d*z) * v z) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z => exp (d*z)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul hv
  apply nonneg_of_mul_nonneg_right _ (exp_pos (d*x))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hp] with z hz
  exact weighted h hz.1 hp hz.2.le

theorem decaying (h : Mode (-d) u v) (hd : 0 < d) :
    AntitoneOn u (Ioi 0) ∧ ∀ x, 0 < x → v x ≤ 0 := by
  have hs : ∀ x, 0 < x → v x ≤ 0 := by
    intro x hx
    have ht : Tendsto (fun z => exp (-d*z) * v z) atTop (𝓝 0) := by
      have he := tendsto_exp_atBot.comp
        ((tendsto_id (x := atTop)).const_mul_atTop_of_neg (neg_neg_of_pos hd))
      simpa [Function.comp_def] using he.mul h.slope
    apply nonpos_of_mul_nonpos_right _ (exp_pos (-d*x))
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop x] with z hz
    exact weighted h hx (hx.trans_le hz) hz
  refine ⟨?_, hs⟩
  exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := v) (convex_Ioi _)
    (fun x hx => (h.du x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h.du x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hs x (interior_subset hx))

/-- The increasing mode has small deficit. A mean-value point in [a/2,a]
bounds the derivative without any uniform data at the regular singularity. -/
theorem deficit (h : Mode d u v) (hv : Tendsto v (𝓝[>] 0) (𝓝 0))
    (ha : 0 < a) (hd : 0 < d) : u a ≤ 1 ∧ d * (1 - u a) ≤ 10 / a := by
  have hm := growing h hv
  have hu : ∀ z, 0 < z → u z ≤ 1 := by
    intro z hz
    apply ge_of_tendsto h.amplitude
    filter_upwards [eventually_ge_atTop z] with x hx
    exact hm hz (hz.trans_le hx) hx
  refine ⟨hu a ha, ?_⟩
  have ha' := half_pos ha
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope u v (half_lt_self ha)
    (fun x hx => (h.du x (ha'.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => h.du x (ha'.trans hx.1))
  have hz' := ha'.trans hz.1
  have hf := flux h hz' (B := 1) (fun x hx => hu x (hz'.trans_le hx))
  have h1 := mul_le_mul_of_nonneg_left (hm hz' ha hz.2.le) hd.le
  have h2 : v z ≤ 2 / a := by
    rw [he, show a - a/2 = a/2 by ring, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [hu a ha, h.pos (a/2) ha']) ha.le
  have h3 : 4 * 1 / z ≤ 8 / a := by
    rw [div_le_div_iff₀ hz' ha]
    linarith [hz.1]
  rw [show (10:ℝ) / a = 2 / a + 8 / a by ring]
  linarith

theorem relative_bound (p : Mode d u v) (q : Mode (-d) w t)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 0)) (ha : 0 < a) (hd : 0 < d) :
    1 - (14 / a) / d ≤ u a / w a ∧ u a / w a ≤ 1 := by
  obtain ⟨hl, hp⟩ := deficit p hv ha hd
  obtain ⟨hm, ht⟩ := decaying q hd
  have hw : 1 ≤ w a := by
    apply le_of_tendsto q.amplitude
    filter_upwards [eventually_ge_atTop a] with z hz
    exact hm ha (ha.trans_le hz) hz
  have hf := flux q ha (B := w a) (fun x hx => hm ha (ha.trans_le hx) hx)
  rw [mul_div_right_comm] at hf
  have h0 := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hw)
  have he := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hw)
    (show 0 ≤ d * (1 - u a) by exact mul_nonneg hd.le (sub_nonneg.mpr hl))
  rw [le_div_iff₀ (q.pos a ha), div_le_iff₀ (q.pos a ha), one_mul]
  refine ⟨?_, hl.trans hw⟩
  rw [sub_mul, one_mul, sub_le_comm, div_mul_eq_mul_div, le_div_iff₀ hd,
    show (14:ℝ) / a = 4 / a + 10 / a by ring]
  linarith only [hf, ht a ha, hp, h0, he]

def degree (l : ℕ) : ℝ := 2 * l + 1

/-- Fixed-degree conditions for the two normalized exterior modes
evaluated at x = cosh a. The horizon condition selects the regular P branch. -/
def Data (a P Q : ℝ) (l : ℕ) : Prop :=
  ∃ u v w t, Mode (degree l) u v ∧ Mode (-(degree l)) w t ∧
    Tendsto v (𝓝[>] 0) (𝓝 0) ∧
    u a = √(sinh a) * P * exp (-(degree l * (a - log 2) / 2)) ∧
    w a = √(sinh a) * Q * exp (degree l * (a - log 2) / 2)

theorem estimate {P Q : ℝ} {l : ℕ} (h : Data a P Q l) (ha : 0 < a) :
    1 - (14 / a) / degree l ≤ (P / Q) * exp (-(degree l * (a - log 2))) ∧
    (P / Q) * exp (-(degree l * (a - log 2))) ≤ 1 := by
  obtain ⟨u, v, w, t, p, q, hv, eu, ew⟩ := h
  have hd : 0 < degree l := by unfold degree; positivity
  have h1 := relative_bound p q hv ha hd
  have hs := (sqrt_pos_of_pos (sinh_pos_iff.mpr ha)).ne'
  rw [eu, ew, mul_div_mul_comm, mul_div_mul_left _ _ hs, ← exp_sub,
    show -(degree l * (a - log 2) / 2) - degree l * (a - log 2) / 2 =
      -(degree l * (a - log 2)) by ring] at h1
  exact h1

theorem ratio {P Q : ℕ → ℝ} {M R : ℝ} (hM : 0 < M) (hR : 2 * M < R)
    (h : ∀ᶠ l in atTop, Data (arcosh (R / M - 1)) (P l) (Q l) l) :
    Tendsto (fun l : ℕ => (P l / Q l) * exp (-((2 * (l : ℝ) + 1) * flatRate M R)))
      atTop (𝓝 1) := by
  have ha : 0 < arcosh (R / M - 1) := by
    apply arcosh_pos
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hM]
    linarith
  have hd : Tendsto degree atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro l
    unfold degree
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have hl := ((tendsto_const_nhds (x := 14 / arcosh (R / M - 1))).div_atTop hd).const_sub 1
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (h.mono fun _ hx => (estimate hx ha).1) (h.mono fun _ hx => (estimate hx ha).2)

/-! Change of dependent variable for the order-two associated Legendre
equation. Here u(z) = H(cosh z), v = u', and (d²-1)/4 = ℓ(ℓ+1). -/

def weight (d z : ℝ) : ℝ := √(sinh z) * exp (-d * (z - log 2) / 2)

def shift (d z : ℝ) : ℝ := (cosh z / sinh z - d) / 2

def scaled (d : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ := weight d z * u z

def rate (d : ℝ) (u v : ℝ → ℝ) (z : ℝ) : ℝ := weight d z * (v z + shift d z * u z)

structure Associated (d : ℝ) (u v : ℝ → ℝ) : Prop where
  pos : ∀ z, 0 < z → 0 < u z
  du : ∀ z, 0 < z → HasDerivAt u (v z) z
  dv : ∀ z, 0 < z → HasDerivAt v
    (((d ^ 2 - 1) / 4 + 4 / sinh z ^ 2) * u z - cosh z / sinh z * v z) z
  amplitude : Tendsto (scaled d u) atTop (𝓝 1)
  slope : Tendsto (rate d u v) atTop (𝓝 0)

theorem weight_deriv (ha : 0 < a) : HasDerivAt (weight d) (weight d a * shift d a) a := by
  have hp := sinh_pos_iff.mpr ha
  have hq := sqrt_pos_of_pos hp
  have he := (((hasDerivAt_id' a).sub_const (log 2)).const_mul (-d)).div_const 2
  apply (((hasDerivAt_sinh a).sqrt hp.ne').mul he.exp).congr_deriv
  unfold weight shift
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem shift_deriv (ha : 0 < a) : HasDerivAt (shift d) (-1 / (2 * sinh a ^ 2)) a := by
  have hp := sinh_pos_iff.mpr ha
  apply ((((hasDerivAt_cosh a).fun_div (hasDerivAt_sinh a) hp.ne').sub_const d).div_const 2).congr_deriv
  field_simp
  nlinarith [cosh_sq a]

theorem transform (h : Associated d u v) : Mode d (scaled d u) (rate d u v) := by
  refine ⟨?_, ?_, ?_, h.amplitude, h.slope⟩
  · intro z hz
    have := sinh_pos_iff.mpr hz
    have := h.pos z hz
    unfold scaled weight
    positivity
  · intro z hz
    apply ((weight_deriv hz).mul (h.du z hz)).congr_deriv
    unfold rate
    ring
  · intro z hz
    have hp := sinh_pos_iff.mpr hz
    apply ((weight_deriv hz).mul ((h.dv z hz).add
      ((shift_deriv hz).mul (h.du z hz)))).congr_deriv
    simp only [Pi.add_apply, Pi.mul_apply, potential, scaled, rate, shift]
    field_simp
    ring_nf
    rw [cosh_sq z]
    ring

theorem data {l : ℕ} (p : Associated (degree l) u v) (q : Associated (-(degree l)) w t)
    (hv : Tendsto (rate (degree l) u v) (𝓝[>] 0) (𝓝 0)) :
    Data a (u a) (w a) l := by
  refine ⟨_, _, _, _, transform p, transform q, hv, ?_, ?_⟩
  · unfold scaled weight
    rw [neg_mul, neg_div]
    ring
  · unfold scaled weight
    rw [neg_neg]
    ring

open MeasureTheory Layer FluidLayer Attenuation Sampling

/-- Theorem 4 with fixed-degree exterior data. No large-degree estimate
on the modes is needed as an input. -/
theorem flat {f g : ℝ → Fluid.State} {b : ℝ → ℝ} {M R r B s : ℝ}
    {Y W U : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {T : ℕ → ℝ} {P P' Q Q' : ℕ → ℝ → ℝ}
    (h : Background f g b s)
    (hp : ∀ᶠ l in atTop, Pair (vacuumK f) (stellarK g b) (Y l) (W l) (frequency l) s)
    (hM : 0 < M) (hR : 2 * M < R)
    (hr : 0 < r) (hb : 0 ≤ B) (hk : ∀ᵐ z, z ∈ Icc 0 r → |H z| ≤ B)
    (hu : ∀ᶠ l in atTop, Riccati H (frequency l ^ 2) 0 r (U l) ∧
      ∀ z ∈ Icc 0 r, 0 < U l z)
    (modes : ∀ᶠ l in atTop, Associated (degree l) (P l) (P' l) ∧
      Associated (-(degree l)) (Q l) (Q' l) ∧
      Tendsto (rate (degree l) (P l) (P' l)) (𝓝[>] 0) (𝓝 0))
    (matching : ∀ᶠ l in atTop, let z := arcosh (R / M - 1)
      W l 0 * (P l z + 2 * T l * Q l z) = Y l 0 * P l z + 2 * T l * (-U l 0) * Q l z)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => M * (1 + cosh (log (T (m n)) / (2 * m n) + log 2)))
      atTop (𝓝 R) := by
  let z := arcosh (R / M - 1)
  apply Radii.flat h hp _ hM hR hm
  exact ⟨(fun l => P l z), (fun l => Q l z), U, H, r, B, hr, hb, hk, hu, matching,
    ratio hM hR (modes.mono fun _ hx => data hx.1 hx.2.1 hx.2.2)⟩

end StellarReconstruction.Legendre
