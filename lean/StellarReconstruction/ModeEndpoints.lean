import StellarReconstruction.Legendre
import StellarReconstruction.FlatData

/-! Section VIII B. Endpoint conditions from the associated Legendre
equation and amplitude information alone. No signs or limits of mode
derivatives are imposed. -/

noncomputable section
namespace StellarReconstruction.ModeEndpoints

open Set Filter Topology Real Legendre

/-- Scaled equation with only the amplitude normalization at infinity. -/
structure Equation (d : ℝ) (u v : ℝ → ℝ) : Prop where
  du : ∀ x, 0 < x → HasDerivAt u (v x) x
  dv : ∀ x, 0 < x → HasDerivAt v (potential x * u x - d * v x) x
  norm : Tendsto u atTop (𝓝 1)

variable {u v w t : ℝ → ℝ} {a d : ℝ}

/-- Select a derivative realizing each dyadic secant. -/
theorem secants (h : Equation d u v) :
    ∃ c : ℝ → ℝ, ∀ x, 0 < x → c x ∈ Ioo x (2*x) ∧
      v (c x) = 2 * (u (2*x) / (2*x)) - u x / x := by
  have hh : ∀ x : ℝ, ∃ y : ℝ, 0 < x → y ∈ Ioo x (2*x) ∧
      v y = 2 * (u (2*x) / (2*x)) - u x / x := by
    intro x
    by_cases hx : 0 < x
    · obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope u v (show x < 2*x by linarith)
        (fun z hz => (h.du z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
        (fun z hz => h.du z (hx.trans hz.1))
      refine ⟨y, fun _ => ⟨hy, ?_⟩⟩
      rw [e, show 2*x-x=x by ring]
      field_simp
    exact ⟨0, fun hp => (hx hp).elim⟩
  exact Classical.skolem.mp hh

theorem energy (h : Equation d u v) :
    MonotoneOn (fun x => exp (d*x) * (u x * v x)) (Ioi 0) := by
  have der : ∀ x, 0 < x → HasDerivAt (fun z => exp (d*z) * (u z * v z))
      (exp (d*x) * (v x ^ 2 + potential x * u x ^ 2)) x := by
    intro x hx
    apply ((((hasDerivAt_id' x).const_mul d).exp).mul
      ((h.du x hx).mul (h.dv x hx))).congr_deriv
    simp only [Pi.mul_apply]
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => exp (d*x) * (v x ^ 2 + potential x * u x ^ 2)) (convex_Ioi _)
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x _
  unfold potential
  positivity

/-- A zero Cauchy pair at any interior point contradicts normalization at
infinity. Use a constant upper bound on the potential away from zero. -/
theorem nonzero (h : Equation d u v) (ha : 0 < a) (hu : u a = 0) : v a ≠ 0 := by
  intro hv
  let C := 1 + 4 / a ^ 2 + 2 * |d|
  let F := fun x => exp (-C*x) * (u x ^ 2 + v x ^ 2)
  let D := fun x => exp (-C*x) * (2*(1 + potential x)*u x*v x - 2*d*v x^2 -
    C*(u x^2 + v x^2))
  have der : ∀ x, a ≤ x → HasDerivAt F (D x) x := by
    intro x hx
    apply ((((hasDerivAt_id' x).const_mul (-C)).exp).mul
      (((h.du x (ha.trans_le hx)).pow 2).add ((h.dv x (ha.trans_le hx)).pow 2))).congr_deriv
    unfold D
    norm_num
    ring
  have anti : AntitoneOn F (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Ici _)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hh : a ≤ x := interior_subset hx
    have hlo : 0 ≤ 1 + potential x := by unfold potential; positivity
    have hhi : potential x ≤ 4 / a ^ 2 := (potential_bound (ha.trans_le hh)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ha.le hh 2))
    unfold D
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    unfold C
    nlinarith only [mul_nonneg hlo (sq_nonneg (u x - v x)),
      mul_le_mul_of_nonneg_right hhi (add_nonneg (sq_nonneg (u x)) (sq_nonneg (v x))),
      mul_nonneg (abs_nonneg d) (sq_nonneg (u x)),
      mul_le_mul_of_nonneg_right (neg_le_abs d) (sq_nonneg (v x))]
  obtain ⟨x, hx, hp⟩ := ((eventually_ge_atTop a).and
    (h.norm.eventually_const_lt zero_lt_one)).exists
  have hs := anti (mem_Ici.mpr le_rfl) hx hx
  simp only [F, hu, hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, mul_zero] at hs
  exact (not_lt.mpr hs) (by positivity)

/-- The energy has one sign along either branch. At an interior
zero it would attain a local extremum, forcing both Cauchy data to vanish. -/
theorem positive (h : Equation d u v)
    (hs : (∀ x, 0 < x → 0 ≤ u x * v x) ∨ (∀ x, 0 < x → u x * v x ≤ 0)) :
    ∀ x, 0 < x → 0 < u x := by
  intro x hx
  by_contra! hle
  obtain ⟨y, hy, hp⟩ := ((eventually_gt_atTop x).and
    (h.norm.eventually_const_lt zero_lt_one)).exists
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hy.le
    (fun s h' => (h.du s (hx.trans_le h'.1)).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Icc (u x) (u y) from ⟨hle, hp.le⟩)
  have hz0 := hx.trans_le hz.1
  have ext : IsLocalExtr (fun s => u s * v s) z := by
    rcases hs with lo | hi
    · left
      filter_upwards [Ioi_mem_nhds hz0] with b hb
      change u z * v z ≤ u b * v b
      rw [he, zero_mul]
      exact lo b hb
    right
    filter_upwards [Ioi_mem_nhds hz0] with b hb
    change u b * v b ≤ u z * v z
    rw [he, zero_mul]
    exact hi b hb
  have e := ext.hasDerivAt_eq_zero ((h.du z hz0).fun_mul (h.dv z hz0))
  rw [he, zero_mul, add_zero] at e
  exact mul_ne_zero (nonzero h hz0 he) (nonzero h hz0 he) e

/-- At either endpoint there are dyadic mean-value points on both
sides of x where the derivative tends to zero. -/
theorem bracket (h : Equation d u v) (L : Filter ℝ)
    (hp : ∀ᶠ x in L, 0 < x)
    (mul : Tendsto (fun x : ℝ => 2*x) L L)
    (half : Tendsto (fun x : ℝ => x/2) L L)
    (squeeze : ∀ c : ℝ → ℝ, (∀ x, 0 < x → c x ∈ Ioo x (2*x)) → Tendsto c L L)
    (hl : Tendsto (fun x => u x / x) L (𝓝 0)) :
    ∃ b c : ℝ → ℝ, Tendsto b L L ∧ Tendsto c L L ∧
      Tendsto (fun x => v (b x)) L (𝓝 0) ∧ Tendsto (fun x => v (c x)) L (𝓝 0) ∧
      ∀ x, 0 < x → 0 < b x ∧ b x < x ∧ x < c x := by
  obtain ⟨c, hc⟩ := secants h
  have ht := squeeze c fun x hx => (hc x hx).1
  have hv : Tendsto (fun x => v (c x)) L (𝓝 0) := by
    have hu := ((hl.comp mul).const_mul 2).sub hl
    rw [mul_zero, sub_zero] at hu
    exact hu.congr' (hp.mono fun x hx => (hc x hx).2.symm)
  refine ⟨_, c, ht.comp half, ht, hv.comp half, hv, ?_⟩
  intro x hx
  obtain ⟨h₁, h₂⟩ := (hc (x/2) (half_pos hx)).1
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h₂
  exact ⟨(half_pos hx).trans h₁, h₂, (hc x hx).1.1⟩

/-- The monotone quantity v + d u has derivative V u. Comparison with
the mean-value points proves a full limit, without differentiating
an asymptotic equivalence. -/
theorem slope (h : Equation d u v) (hu : ∀ x, 0 < x → 0 < u x)
    {L : Filter ℝ} (hp : ∀ᶠ x in L, 0 < x) {C : ℝ} (hl : Tendsto u L (𝓝 C))
    {b c : ℝ → ℝ} (hb : Tendsto b L L) (hc : Tendsto c L L)
    (vb : Tendsto (fun x => v (b x)) L (𝓝 0))
    (vc : Tendsto (fun x => v (c x)) L (𝓝 0))
    (ord : ∀ x, 0 < x → 0 < b x ∧ b x < x ∧ x < c x) :
    Tendsto v L (𝓝 0) := by
  let F := fun x => v x + d * u x
  have der : ∀ x, 0 < x → HasDerivAt F (potential x * u x) x := by
    intro x hx
    apply ((h.dv x hx).add ((h.du x hx).const_mul d)).congr_deriv
    ring
  have inc : MonotoneOn F (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => potential x * u x) (convex_Ioi _)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have := hu x (interior_subset hx)
    unfold potential
    positivity
  have he : Tendsto F L (𝓝 (0 + d * C)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (vb.add ((hl.comp hb).const_mul d)) (vc.add ((hl.comp hc).const_mul d)) ?_ ?_
    · filter_upwards [hp] with x hx
      exact inc (ord x hx).1 hx (ord x hx).2.1.le
    filter_upwards [hp] with x hx
    exact inc hx (hx.trans (ord x hx).2.2) (ord x hx).2.2.le
  simpa only [F, add_sub_cancel_right] using he.sub (hl.const_mul d)

theorem terminal (h : Equation d u v) :
    ∃ b c : ℝ → ℝ, Tendsto b atTop atTop ∧ Tendsto c atTop atTop ∧
      Tendsto (fun x => v (b x)) atTop (𝓝 0) ∧ Tendsto (fun x => v (c x)) atTop (𝓝 0) ∧
      ∀ x, 0 < x → 0 < b x ∧ b x < x ∧ x < c x := by
  refine bracket h _ (eventually_gt_atTop 0)
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)) ?_ ?_ (h.norm.div_atTop tendsto_id)
  · exact tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
  intro c hc
  exact tendsto_atTop_mono' _ ((eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
    (hc x hx).1.le) tendsto_id

theorem to_mode (h : Equation d u v) (hu : ∀ x, 0 < x → 0 < u x) : Mode d u v := by
  obtain ⟨_, _, hb, hc, vb, vc, ord⟩ := terminal h
  exact ⟨hu, h.du, h.dv, h.norm, slope h hu (eventually_gt_atTop 0) h.norm hb hc vb vc ord⟩

theorem recessive (h : Equation d u v) (hd : d < 0) : Mode d u v := by
  obtain ⟨_, c, _, hc, _, vc, ord⟩ := terminal h
  have he := tendsto_exp_atBot.comp (hc.const_mul_atTop_of_neg hd)
  have ht := he.mul ((h.norm.comp hc).mul vc)
  rw [zero_mul] at ht
  apply to_mode h
  apply positive h
  right
  intro x hx
  apply nonpos_of_mul_nonpos_right _ (exp_pos (d*x))
  apply ge_of_tendsto ht
  filter_upwards [hc.eventually (eventually_ge_atTop x)] with z hz
  exact energy h hx (hx.trans_le hz) hz

theorem regular (h : Equation d u v) (h0 : Tendsto (fun x => u x / x) (𝓝[>] 0) (𝓝 0)) :
    Mode d u v ∧ Tendsto v (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have mul : Tendsto (fun x : ℝ => 2*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun _ hx => mul_pos (by norm_num) hx⟩
    simpa using hid.const_mul 2
  have half : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hid.div_const 2, hp.mono fun _ hx => half_pos hx⟩
  have lim : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hh := h0.mul hid
    rw [zero_mul] at hh
    exact hh.congr' (hp.mono fun _ hx => div_mul_cancel₀ _ hx.ne')
  have sq : ∀ c : ℝ → ℝ, (∀ x, 0 < x → c x ∈ Ioo x (2*x)) →
      Tendsto c (𝓝[>] 0) (𝓝[>] 0) := by
    intro c hc
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hid (tendsto_nhdsWithin_iff.mp mul).1 (hp.mono fun x hx => (hc x hx).1.le)
      (hp.mono fun x hx => (hc x hx).2.le), hp.mono fun x hx => hx.trans (hc x hx).1⟩
  obtain ⟨b, c, hb, hc, vb, vc, ord⟩ := bracket h _ hp mul half sq h0
  have ht := (Real.continuous_exp.continuousAt.tendsto.comp ((hid.comp hc).const_mul d)).mul ((lim.comp hc).mul vc)
  rw [zero_mul, mul_zero] at ht
  have hu : ∀ x, 0 < x → 0 < u x := by
    apply positive h
    left
    intro x hx
    apply nonneg_of_mul_nonneg_right _ (exp_pos (d*x))
    apply le_of_tendsto ht
    filter_upwards [hc.eventually (Ioo_mem_nhdsGT hx)] with z hz
    exact energy h hz.1 hx hz.2.le
  exact ⟨to_mode h hu, slope h hu hp lim hb hc vb vc ord⟩

/-- Unscaled associated Legendre equation in z, with x = cosh z. -/
structure Radial (d : ℝ) (u v : ℝ → ℝ) : Prop where
  du : ∀ z, 0 < z → HasDerivAt u (v z) z
  dv : ∀ z, 0 < z → HasDerivAt v
    (((d ^ 2 - 1) / 4 + 4 / sinh z ^ 2) * u z - cosh z / sinh z * v z) z

theorem transform_eq (h : Radial d u v) (hn : Tendsto (scaled d u) atTop (𝓝 1)) :
    Equation d (scaled d u) (rate d u v) := by
  refine ⟨?_, ?_, hn⟩
  · intro z hz
    apply ((weight_deriv hz).mul (h.du z hz)).congr_deriv
    unfold rate
    ring
  intro z hz
  have hp := sinh_pos_iff.mpr hz
  apply ((weight_deriv hz).mul ((h.dv z hz).add
    ((shift_deriv hz).mul (h.du z hz)))).congr_deriv
  simp only [Pi.add_apply, Pi.mul_apply, potential, scaled, rate, shift]
  field_simp
  ring_nf
  rw [cosh_sq z]
  ring

theorem unscale (h : Radial d u v) (m : Mode d (scaled d u) (rate d u v)) :
    Associated d u v := by
  refine ⟨?_, h.du, h.dv, m.amplitude, m.slope⟩
  intro z hz
  exact pos_of_mul_pos_right (m.pos z hz) (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)

/-- The elementary hyperbolic factors discarded in the infinity
normalizations both tend to one. -/
theorem hyperbolic :
    Tendsto (fun z => √(sinh z) * exp (-(z - log 2)/2)) atTop (𝓝 1) ∧
    Tendsto (fun z => cosh z / exp (z - log 2)) atTop (𝓝 1) := by
  have h := tendsto_exp_atBot.comp ((tendsto_id (x := atTop)).const_mul_atTop_of_neg
    (by norm_num : (-2 : ℝ) < 0))
  constructor
  · have hs := (h.const_sub 1).sqrt
    rw [sub_zero, Real.sqrt_one] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hp := sinh_pos_iff.mpr hz
    change √(1 - exp (-2*z)) = _
    apply (Real.sqrt_eq_iff_eq_sq (by
      have hh := Real.exp_le_one_iff.mpr (show -2*z ≤ 0 by linarith)
      linarith) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt hp.le, ← Real.exp_nat_mul,
      show (↑(2:ℕ) : ℝ) * (-(z - log 2)/2) = log 2 - z by norm_num; ring,
      Real.exp_sub, Real.exp_log (by norm_num), Real.sinh_eq,
      show -2*z = -z - z by ring, Real.exp_sub]
    field_simp
  have hc := h.const_add 1
  rw [add_zero] at hc
  apply hc.congr'
  filter_upwards with z
  change 1 + exp (-2*z) = _
  rw [show -2*z = -z - z by ring, Real.exp_sub, Real.cosh_eq, Real.exp_sub,
    Real.exp_log (by norm_num)]
  field_simp

theorem growing_norm {l : ℕ} (h : Tendsto (fun z => u z / cosh z ^ l) atTop (𝓝 1)) :
    Tendsto (scaled (degree l) u) atTop (𝓝 1) := by
  have ht := (hyperbolic.1.mul (hyperbolic.2.pow l)).mul h
  rw [one_pow, one_mul, one_mul] at ht
  apply ht.congr'
  filter_upwards with z
  unfold scaled weight degree
  rw [show -(2 * (l:ℝ) + 1) * (z - log 2) / 2 =
    -(z - log 2)/2 - (l:ℝ)*(z - log 2) by ring, Real.exp_sub _ ((l:ℝ)*(z - log 2)),
    Real.exp_nat_mul, div_pow]
  have := Real.cosh_pos z
  field_simp

theorem decaying_norm {l : ℕ} (h : Tendsto (fun z => u z * cosh z ^ (l+1)) atTop (𝓝 1)) :
    Tendsto (scaled (-(degree l)) u) atTop (𝓝 1) := by
  have ht := (hyperbolic.1.div (hyperbolic.2.pow (l+1)) (by simp)).mul h
  rw [one_pow, div_one, one_mul] at ht
  apply ht.congr'
  filter_upwards with z
  unfold scaled weight degree
  simp only [Pi.div_apply]
  rw [show - -(2 * (l:ℝ) + 1) * (z - log 2) / 2 =
    -(z - log 2)/2 + (↑(l+1 : ℕ) : ℝ)*(z - log 2) by push_cast; ring, Real.exp_add,
    Real.exp_nat_mul, div_pow]
  have := Real.cosh_pos z
  field_simp

/-- The order-two regular mode has a finite H(x)/(x-1) limit at the
horizon. Its value need not be known. -/
def Horizon (u : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, Tendsto (fun z => u z / (cosh z - 1)) (𝓝[>] 0) (𝓝 c)

theorem at_horizon (h : Horizon u) :
    Tendsto (fun z => scaled d u z / z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc⟩ := h
  have hw : Continuous (weight d) := by unfold weight; fun_prop
  have he : Tendsto (fun z => (cosh z - 1) / z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [smul_eq_mul, zero_add, cosh_zero, sinh_zero, div_eq_inv_mul]
      using (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_cosh 0)).mono_left
        (nhdsGT_le_nhdsNE 0)
  have ht := ((hw.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul hc).mul he
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : 0 < z := hz
  have hh : 0 < cosh z - 1 := sub_pos.mpr (one_lt_cosh.mpr hz'.ne')
  unfold scaled
  field_simp

/-- Inputs for one degree. They specify the unscaled associated Legendre
equations and three amplitude limits in the original x variable. -/
structure PairData (l : ℕ) (u v w t : ℝ → ℝ) : Prop where
  growing : Radial (degree l) u v
  decaying : Radial (-(degree l)) w t
  horizon : Horizon u
  p : Tendsto (fun z => u z / cosh z ^ l) atTop (𝓝 1)
  q : Tendsto (fun z => w z * cosh z ^ (l+1)) atTop (𝓝 1)

theorem endpoints {l : ℕ} (h : PairData l u v w t) :
    Associated (degree l) u v ∧ Associated (-(degree l)) w t ∧
      Tendsto (rate (degree l) u v) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨m, hm⟩ := regular (transform_eq h.growing (growing_norm h.p)) (at_horizon h.horizon)
  have hd : 0 < degree l := by unfold degree; positivity
  exact ⟨unscale h.growing m, unscale h.decaying
    (recessive (transform_eq h.decaying (decaying_norm h.q)) (neg_neg_of_pos hd)), hm⟩

theorem estimate {l : ℕ} (h : PairData l u v w t) (ha : 0 < a) :
    1 - (14 / a) / degree l ≤ (u a / w a) * exp (-(degree l * (a - log 2))) ∧
    (u a / w a) * exp (-(degree l * (a - log 2))) ≤ 1 := by
  obtain ⟨p, q, hv⟩ := endpoints h
  exact Legendre.estimate (data p q hv) ha

open MeasureTheory Layer FluidLayer Attenuation Sampling

/-- The flat recovery formula with the original amplitude normalizations.
The physical matching and the Riccati flow data remain inputs. -/
theorem flat_with_flow {f g : ℝ → Fluid.State} {b : ℝ → ℝ} {M R r B s : ℝ}
    {Y W U : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {T : ℕ → ℝ} {P P' Q Q' : ℕ → ℝ → ℝ}
    (h : Background f g b s)
    (hp : ∀ᶠ l in atTop, Pair (vacuumK f) (stellarK g b) (Y l) (W l) (frequency l) s)
    (hM : 0 < M) (hR : 2 * M < R)
    (hr : 0 < r) (hb : 0 ≤ B) (hk : ∀ᵐ z, z ∈ Icc 0 r → |H z| ≤ B)
    (hu : ∀ᶠ l in atTop, Riccati H (frequency l ^ 2) 0 r (U l) ∧
      ∀ z ∈ Icc 0 r, 0 < U l z)
    (modes : ∀ᶠ l in atTop, PairData l (P l) (P' l) (Q l) (Q' l))
    (matching : ∀ᶠ l in atTop, let z := arcosh (R / M - 1)
      W l 0 * (P l z + 2 * T l * Q l z) = Y l 0 * P l z + 2 * T l * (-U l 0) * Q l z)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => M * (1 + cosh (log (T (m n)) / (2 * m n) + log 2)))
      atTop (𝓝 R) :=
  Legendre.flat h hp hM hR hr hb hk hu (modes.mono fun _ h' => endpoints h') matching hm

/-- In hyperbolic radius the transformed decaying exterior column
is M sinh²(z) Q(z). The factor M drops out of its logarithmic slope. -/
def shape (w : ℝ → ℝ) (z : ℝ) := sinh z ^ 2 * w z

def current (w t : ℝ → ℝ) (z : ℝ) :=
  (t z + 2 * (cosh z / sinh z) * w z) / sinh z

theorem shape_deriv {l : ℕ} (h : PairData l u v w t) (ha : 0 < a) :
    HasDerivAt (shape w) (sinh a ^ 3 * current w t a) a := by
  have hp := sinh_pos_iff.mpr ha
  apply (((hasDerivAt_sinh a).pow 2).mul (h.decaying.du a ha)).congr_deriv
  unfold current
  norm_num
  field_simp
  ring

theorem current_deriv {l : ℕ} (h : PairData l u v w t) (ha : 0 < a) :
    HasDerivAt (current w t) ((((l:ℝ)-1)*(l+2)) * w a / sinh a) a := by
  have hp := sinh_pos_iff.mpr ha
  have coth := (hasDerivAt_cosh a).fun_div (hasDerivAt_sinh a) hp.ne'
  apply (((h.decaying.dv a ha).add ((coth.const_mul 2).mul (h.decaying.du a ha))).fun_div
    (hasDerivAt_sinh a) hp.ne').congr_deriv
  simp only [Pi.mul_apply, Pi.add_apply, degree]
  field_simp
  ring_nf
  rw [cosh_sq]
  ring

theorem shape_limit {l : ℕ} (h : PairData l u v w t) (hl : 2 ≤ l) :
    Tendsto (shape w) atTop (𝓝 0) := by
  have ht : Tendsto cosh atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
    intro z
    rw [cosh_eq]
    linarith [exp_pos (-z)]
  have he := (h.q.div_atTop ((tendsto_pow_atTop (by omega : l-1 ≠ 0)).comp ht)).sub
    (h.q.div_atTop ((tendsto_pow_atTop (by omega : l+1 ≠ 0)).comp ht))
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with z
  have hc := cosh_pos z
  have eq : cosh z ^ (l+1) = cosh z ^ (l-1) * cosh z ^ 2 := by
    rw [← pow_add, show l-1+2=l+1 by omega]
  simp only [Function.comp_apply, shape, sinh_sq, eq]
  field_simp

theorem current_neg {l : ℕ} (h : PairData l u v w t) (hl : 2 ≤ l) (ha : 0 < a) :
    current w t a < 0 := by
  have q := (endpoints h).2.1
  have mono : StrictMonoOn (current w t) (Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => (((l:ℝ)-1)*(l+2)) * w x / sinh x)
      (convex_Ioi _) (fun x hx => (current_deriv h hx).continuousAt.continuousWithinAt)
      (fun x hx => (current_deriv h (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hz : 0 < x := interior_subset hx
    have hℓ : (2:ℝ) ≤ l := by exact_mod_cast hl
    have h₁ : 0 < (l : ℝ) - 1 := by linarith
    have h₂ := q.pos x hz
    have h₃ := sinh_pos_iff.mpr hz
    positivity
  by_contra! hle
  have hp := sinh_pos_iff.mpr ha
  have pos := mul_pos (pow_pos hp 2) (q.pos a ha)
  obtain ⟨y, hy, lo⟩ := ((eventually_gt_atTop a).and
    ((shape_limit h hl).eventually_lt_const pos)).exists
  obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_slope (shape w)
    (fun s => sinh s ^ 3 * current w t s) hy
    (fun s hs => (shape_deriv h (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => shape_deriv h (ha.trans hs.1))
  have hz0 := ha.trans hz.1
  have hs := mul_pos (pow_pos (sinh_pos_iff.mpr hz0) 3)
    (hle.trans_lt (mono ha hz0 hz.1))
  rw [eq] at hs
  exact hs.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo.le) (sub_nonneg.mpr hy.le))

def reverse (a : ℝ) (w t : ℝ → ℝ) (x : ℝ) :=
  -(t (a+x) / w (a+x) + 2 * (cosh (a+x) / sinh (a+x)))

def coefficient (a x : ℝ) := -3 * (cosh (a+x) / sinh (a+x))

theorem reverse_pos {l : ℕ} (h : PairData l u v w t) (hl : 2 ≤ l)
    {x : ℝ} (hz : 0 < a+x) : 0 < reverse a w t x := by
  have hs := sinh_pos_iff.mpr hz
  have hq := (endpoints h).2.1.pos _ hz
  have he := current_neg h hl hz
  unfold current at he
  rw [div_lt_iff₀ hs, zero_mul] at he
  unfold reverse
  rw [neg_pos, ← lt_sub_iff_add_lt, div_lt_iff₀ hq]
  linarith

theorem reverse_deriv {l : ℕ} (h : PairData l u v w t) (hl : 2 ≤ l)
    {x : ℝ} (hz : 0 < a+x) :
    HasDerivAt (reverse a w t)
      (reverse a w t x ^ 2 - coefficient a x * reverse a w t x - frequency l ^ 2) x := by
  have hs := sinh_pos_iff.mpr hz
  have hq := (endpoints h).2.1.pos _ hz
  have c := (hasDerivAt_cosh _).fun_div (hasDerivAt_sinh _) hs.ne'
  have r := (h.decaying.dv _ hz).fun_div (h.decaying.du _ hz) hq.ne'
  apply (((r.add (c.const_mul 2)).neg).comp x ((hasDerivAt_id' x).const_add a)).congr_deriv
  unfold coefficient reverse degree frequency
  have hℓ : (2:ℝ) ≤ l := by exact_mod_cast hl
  rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
  field_simp
  ring_nf
  rw [cosh_sq]
  ring

theorem coefficient_cont (ha : 0 < a) :
    ContinuousOn (coefficient a) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_const.mul
    ((continuous_cosh.comp (continuous_const.add continuous_id)).continuousOn.div
      (continuous_sinh.comp (continuous_const.add continuous_id)).continuousOn
      fun _ hx => (sinh_pos_iff.mpr (add_pos_of_pos_of_nonneg ha hx.1)).ne')

theorem reversed_flow {l : ℕ} (h : PairData l u v w t) (hl : 2 ≤ l) (ha : 0 < a) :
    Riccati (coefficient a) (frequency l ^ 2) 0 1 (reverse a w t) ∧
      ∀ x ∈ Icc 0 1, 0 < reverse a w t x := by
  let D := fun x => reverse a w t x ^ 2 - coefficient a x * reverse a w t x - frequency l ^ 2
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (reverse a w t) (D x) x := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ hx => reverse_deriv h hl (add_pos_of_pos_of_nonneg ha hx.1)
  have hc : ContinuousOn (reverse a w t) (uIcc 0 1) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have dc : ContinuousOn D (uIcc 0 1) :=
    ((hc.pow 2).sub ((coefficient_cont ha).mul hc)).sub continuousOn_const
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn dc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 left_mem_uIcc)
  have lip : LipschitzOnWith ⟨B,hB0⟩ (reverse a w t) (uIcc 0 1) :=
    (convex_uIcc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => hB x hx)
  exact ⟨⟨lip.absolutelyContinuousOnInterval, Eventually.of_forall hd⟩,
    fun _ hx => reverse_pos h hl (add_pos_of_pos_of_nonneg ha hx.1)⟩

/-- Theorem 4 with no supplied slope, coefficient bound or flow for Q.
The matching equation uses the logarithmic derivative of sinh²(z) Q. -/
theorem flat {f g : ℝ → Fluid.State} {b : ℝ → ℝ} {M R s : ℝ}
    {Y W : ℕ → ℝ → ℝ} {T : ℕ → ℝ} {P P' Q Q' : ℕ → ℝ → ℝ}
    (h : Background f g b s)
    (hp : ∀ᶠ l in atTop, Pair (vacuumK f) (stellarK g b) (Y l) (W l) (frequency l) s)
    (hM : 0 < M) (hR : 2 * M < R)
    (modes : ∀ᶠ l in atTop, PairData l (P l) (P' l) (Q l) (Q' l))
    (matching : ∀ᶠ l in atTop, let z := arcosh (R / M - 1)
      W l 0 * (P l z + 2 * T l * Q l z) = Y l 0 * P l z +
        2 * T l * (Q' l z / Q l z + 2 * (cosh z / sinh z)) * Q l z)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => M * (1 + cosh (log (T (m n)) / (2 * m n) + log 2)))
      atTop (𝓝 R) := by
  let a := arcosh (R / M - 1)
  have ha : 0 < a := by
    apply arcosh_pos
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hM]
    linarith
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (coefficient_cont ha)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 left_mem_uIcc)
  apply flat_with_flow (U := fun l => reverse a (Q l) (Q' l)) (H := coefficient a)
    h hp hM hR zero_lt_one hB0 _ _ modes _ hm
  · apply Eventually.of_forall
    intro x hx
    rw [← Real.norm_eq_abs]
    exact hB x (by rwa [uIcc_of_le zero_le_one])
  · filter_upwards [modes, eventually_ge_atTop 2] with l hl hl'
    exact reversed_flow hl hl' ha
  simpa only [reverse, add_zero, neg_neg, a] using matching

/-- The area-radius version of a radial mode in the hyperbolic chart. -/
def areal (M : ℝ) (u : ℝ → ℝ) (r : ℝ) := u (arcosh (r/M - 1))

theorem areal_signs {l : ℕ} (h : PairData l u v w t) (hl : 2 ≤ l)
    {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    DifferentiableAt ℝ (FlatData.column M (areal M u)) r ∧
    DifferentiableAt ℝ (FlatData.column M (areal M w)) r ∧
    0 < FlatData.column M (areal M w) r ∧ deriv (FlatData.column M (areal M w)) r < 0 := by
  let z := fun y => arcosh (y/M - 1)
  have he : ∀ y, 2 * M < y → 1 < y/M - 1 := by
    intro y hy
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hM]
    linarith
  have ha : 0 < z r := arcosh_pos (he r hr)
  have hs := sinh_pos_iff.mpr ha
  have dz : HasDerivAt z ((sinh (z r))⁻¹ * (1/M)) r := by
    unfold z
    rw [sinh_arcosh (he r hr).le]
    have dx := (((hasDerivAt_id' r).div_const M).sub_const 1)
    have dz' := (hasDerivAt_arcosh (he r hr)).comp r (h := fun y => y / M - 1) dx
    exact dz'
  have ds := (((hasDerivAt_id' r).mul ((hasDerivAt_id' r).sub_const (2*M))).div_const M)
  have hw : HasDerivAt (FlatData.column M (areal M w))
      (M * ((sinh (z r)^3 * current w t (z r)) * ((sinh (z r))⁻¹ * (1/M)))) r := by
    apply (((shape_deriv h ha).comp r dz).const_mul M).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy
    simp only [FlatData.column, areal, FlatData.scale, shape, Function.comp_apply,
      z, sinh_sq, cosh_arcosh (he y hy).le]
    field_simp
    ring
  refine ⟨(((h.growing.du _ ha).comp r dz).mul ds).differentiableAt,
    hw.differentiableAt, ?_, ?_⟩
  · have hpos : 0 < FlatData.scale M r :=
      div_pos (mul_pos ((by positivity : 0 < 2*M).trans hr) (sub_pos.mpr hr)) hM
    exact mul_pos ((endpoints h).2.1.pos _ ha) hpos
  rw [hw.deriv]
  exact mul_neg_of_pos_of_neg hM (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hs 3) (current_neg h hl ha)) (by positivity))

/-- The exterior columns for Theorem 1 with all sign and
differentiability conditions inferred from the physical modes. -/
def modes {l : ℕ} (h : PairData l u v w t) (hl : 2 ≤ l)
    {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) : FlatData.Modes M r :=
  let hs := areal_signs h hl hM hr
  ⟨areal M u, areal M w, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

end StellarReconstruction.ModeEndpoints
