import StellarReconstruction.PhysicalRecovery

/-! Section III A. Exterior matching from the measured ratio of the two
metric amplitudes. Take s = r in the vacuum and normalize X = H/w. -/

noncomputable section
namespace StellarReconstruction.FlatData

open Set Filter Topology PhysicalRecovery TidalMode StringModel Spectral Inverse
  TheoremOne IntegralInverse

variable {ι : Type*} {M r : ℝ} {l : ℕ} {u : ℝ} {p q : Star 0 M r}

def scale (M t : ℝ) := t * (t - 2 * M) / M

def square (M r : ℝ) := (M / r) ^ 2 / (1 - 2 * (M / r))

def column (M : ℝ) (P : ℝ → ℝ) (t : ℝ) := P t * scale M t

/-- The two normalized radial functions evaluated in areal radius.
Only the signs of the decaying column are needed here. -/
structure Modes (M r : ℝ) where
  P : ℝ → ℝ
  Q : ℝ → ℝ
  dp : DifferentiableAt ℝ (column M P) r
  dq : DifferentiableAt ℝ (column M Q) r
  pos : 0 < column M Q r
  neg : deriv (column M Q) r < 0

def basis (b : Modes M r) : Basis :=
  ⟨column M b.P r, 2 * column M b.Q r,
    square M r * deriv (column M b.P) r, 2 * (square M r * deriv (column M b.Q) r)⟩

/-- Coefficients of H, with no supplied coefficients of the derivative.
The sign and nonvanishing of the growing coefficient are not assumed. -/
def Measured (p : Star 0 M r) (l : ℕ) (b : Modes M r) (u : ℝ) : Prop :=
  ∃ (m : Mode) (A B : ℝ), Physical p.x p.τ l m ∧ m.s 0 = r ∧
    (∀ᶠ t in 𝓝 r, m.ρ t / m.v t = scale M t) ∧
    (∀ᶠ t in 𝓝 r, m.H t = A * b.P t + B * b.Q t) ∧ u = B / (2 * A)

theorem vacuum (p : Star 0 M r) : p.x.v 0 ^ 2 = square M r := by
  have hh := p.phases.metric 0 le_rfl
  have h := p.phases.hydro 0 le_rfl
  have e := p.phases.radial 0 le_rfl
  rw [p.sphere.mass, p.sphere.radius, p.sphere.pressure, mul_zero,
    zero_mul, add_zero, add_zero] at h
  rw [p.sphere.mass, p.sphere.radius, zero_mul, add_zero] at e
  unfold square
  rw [← e, ← h, mul_pow, mul_div_cancel_left₀ _ (pow_pos hh 2).ne']

/-- The exterior identity for H fixes both X and Π at the sphere. -/
theorem columns {b : Modes M r} {m : Mode} {A B : ℝ}
    (hm : Physical p.x p.τ l m) (hs : m.s 0 = r)
    (hw : ∀ᶠ t in 𝓝 r, m.ρ t / m.v t = scale M t)
    (he : ∀ᶠ t in 𝓝 r, m.H t = A * b.P t + B * b.Q t) :
    field m 0 = A * column M b.P r + B * column M b.Q r ∧
    -inward m 0 = square M r * (A * deriv (column M b.P) r + B * deriv (column M b.Q) r) := by
  let X := fun s => amplitude (m.ρ s) (m.v s) (m.H s)
  have ex : X =ᶠ[𝓝 r] fun t => A * column M b.P t + B * column M b.Q t := by
    filter_upwards [hw, he] with t ht ht'
    unfold X amplitude column
    rw [ht', ← ht, mul_div_assoc]
    ring
  have dx := ((b.dp.hasDerivAt.const_mul A).add
    (b.dq.hasDerivAt.const_mul B)).congr_of_eventuallyEq ex
  have hv : 0 < m.v (m.s 0) := by
    rw [hm.gravity 0 le_rfl, p.coordinate.start]
    exact BackgroundFlow.slope_pos p.phases 0 le_rfl (p.active 0 le_rfl)
  have hv2 : m.v (m.s 0) ^ 2 = square M r := by
    rw [hm.gravity 0 le_rfl, p.coordinate.start, vacuum p]
  have hr : 0 < m.ρ (m.s 0) := by
    rw [hm.scale 0 le_rfl, p.coordinate.start]
    exact mul_pos (p.phases.radius 0 le_rfl) (p.phases.lapse 0 le_rfl)
  obtain ⟨_, _, h0, _, sm⟩ := hm.phases
  obtain ⟨_, dr, dv, da, df, dh, dj⟩ := sm 0 le_rfl h0
  have d := (phase_reduction hr hv dr dv da df dh dj).1
  refine ⟨?_, ?_⟩
  · change X (m.s 0) = _
    rw [hs]
    exact ex.eq_of_nhds
  conv at dx => arg -1; rw [← hs]
  have ed := d.unique dx
  unfold inward
  rw [neg_neg, ← ed, ← hv2, mul_div_cancel₀ _ (pow_pos hv 2).ne']

/-- Positivity of both X and Π rules out a purely decaying exterior.
Thus the measured quotient is well defined, including at zero Love number. -/
theorem transfer (hl : 2 ≤ l) {b : Modes M r} (h : Measured p l b u) :
    Observed p.x p.τ l (basis b) u := by
  obtain ⟨m, A, B, hm, hs, hw, he, hu⟩ := h
  obtain ⟨hx, hp⟩ := columns (b := b) hm hs hw he
  have hd := decaying p.phases p.coordinate p.active hl hm
  have ha : A ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at hx hp
    have hB := pos_of_mul_pos_left ((hd.pos 0 le_rfl).trans_eq hx) b.pos.le
    have hneg := WeylSolution.derivative_neg (reduced p).regular.pos (eigenvalue_pos hl) hd
      (show (0 : ℝ) ≤ 0 from le_rfl)
    have hpos := (neg_pos.mpr hneg).trans_eq hp
    rw [← vacuum p] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_neg_of_pos_of_neg hB b.neg).le)
  refine ⟨m, hm, A, ?_, ?_⟩
  · rw [hx, hu]
    simp only [basis]
    field_simp
  rw [hp, hu]
  simp only [basis]
  field_simp

theorem single_star (inv : StringInjectivity)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (b : ι → Modes M r) (d : ι → ℝ)
    (hx : ∀ i, Measured p (l i) (b i) (d i)) (hy : ∀ i, Measured q (l i) (b i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields :=
  PhysicalRecovery.single_star p q inv l hl hinj hd (fun i => basis (b i)) d
    (fun i => transfer (hl i) (hx i)) (fun i => transfer (hl i) (hy i))

theorem ordered (ho : OrderedPrimitives (string p) (string q))
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hu : ∀ n : ℕ, ∃ i, n ≤ l i)
    (b : ι → Modes M r) (d : ι → ℝ)
    (hx : ∀ i, Measured p (l i) (b i) (d i)) (hy : ∀ i, Measured q (l i) (b i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields :=
  PhysicalRecovery.ordered p q ho l hl hu (fun i => basis (b i)) d
    (fun i => transfer (hl i) (hx i)) (fun i => transfer (hl i) (hy i))

theorem analytic (hf : RightAnalytic (string p)) (hg : RightAnalytic (string q))
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hu : ∀ n : ℕ, ∃ i, n ≤ l i)
    (b : ι → Modes M r) (d : ι → ℝ)
    (hx : ∀ i, Measured p (l i) (b i) (d i)) (hy : ∀ i, Measured q (l i) (b i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields :=
  ordered (of_nonoscillatory (reduced p).regular (reduced q).regular (local_order hf hg))
    l hl hu b d hx hy

end StellarReconstruction.FlatData
