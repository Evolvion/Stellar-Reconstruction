import StellarReconstruction.Surface

/-! Section VIII B. From the interior and reversed exterior Riccati flows
and the leading Legendre ratio (54) to the flat observable limits. -/

noncomputable section
namespace StellarReconstruction.FlatMatching

open Set Filter Topology MeasureTheory Layer Attenuation RadiusLaws Sampling

variable {g K L : ℝ → ℝ} {Y W : ℕ → ℝ → ℝ} {T : ℕ → ℝ} {b d C M R : ℝ}

/-- The algebra of (53). The three slopes are y⋆, yBH and yQ respectively.
P and Q are the normalized growing and decaying modes at the surface. -/
theorem modal_ratio {P Q t s p q : ℝ} (hQ : Q ≠ 0) (hg : 0 < s - q)
    (hm : s * (P + 2 * t * Q) = p * P + 2 * t * q * Q) :
    t = (1/2 : ℝ) * (P / Q) * ((p - s) / (s - q)) := by
  field_simp
  linarith

/-- Uniform slope control at the starting point of any fixed positive layer,
with no prescribed initial slope at the other endpoint. -/
theorem slope_ratio {H : ℝ → ℝ} {V : ℕ → ℝ → ℝ} {r B : ℝ}
    (hr : 0 < r) (hb : 0 ≤ B) (hk : ∀ᵐ z, z ∈ Icc 0 r → |H z| ≤ B)
    (hs : ∀ᶠ l in atTop, Riccati H (frequency l ^ 2) 0 r (V l) ∧
      ∀ z ∈ Icc 0 r, 0 < V l z) :
    Tendsto (fun l => V l 0 / frequency l) atTop (𝓝 1) := by
  let A := B + 2 / (r - 0)
  have he := (tendsto_const_nhds (x := A)).div_atTop frequency_top
  have hu := he.const_add 1
  have hv := he.const_sub 1
  rw [add_zero] at hu
  rw [sub_zero] at hv
  have h : ∀ᶠ l in atTop,
      1 - A / frequency l ≤ V l 0 / frequency l ∧
      V l 0 / frequency l ≤ 1 + A / frequency l := by
    filter_upwards [hs, frequency_top.eventually (eventually_gt_atTop 0),
      frequency_top.eventually (eventually_ge_atTop A)] with l hl hν ha
    have hu' : A ≤ 2 * frequency l := by linarith
    have hj : |V l 0 - frequency l| ≤ A :=
      SlopeBound.uniform hν hb hr hu' hl.1 hl.2 hk 0 ⟨le_rfl, le_rfl⟩
    rw [abs_le] at hj
    rw [le_div_iff₀ hν, div_le_iff₀ hν, sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hν.ne']
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hv hu
    (h.mono fun _ h' => h'.1) (h.mono fun _ h' => h'.2)

/-- Y and W denote the black-hole and stellar slopes with the surface at
depth zero. T is the mass-normalized tidal response. U is −yQ in the
reversed exterior coordinate and H is the corresponding coefficient.
Only the leading ratio of the two Legendre amplitudes is required. -/
structure Exterior (Y W : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (M R : ℝ) where
  P : ℕ → ℝ
  Q : ℕ → ℝ
  U : ℕ → ℝ → ℝ
  H : ℝ → ℝ
  length : ℝ
  bound : ℝ
  positive_length : 0 < length
  nonneg_bound : 0 ≤ bound
  bounded : ∀ᵐ z, z ∈ Icc 0 length → |H z| ≤ bound
  reversed : ∀ᶠ l in atTop, Riccati H (frequency l ^ 2) 0 length (U l) ∧
    ∀ z ∈ Icc 0 length, 0 < U l z
  match_modes : ∀ᶠ l in atTop, W l 0 * (P l + 2 * T l * Q l) =
    Y l 0 * P l + 2 * T l * (-U l 0) * Q l
  legendre : Tendsto (fun l : ℕ =>
    (P l / Q l) * Real.exp (-((2 * (l : ℝ) + 1) * flatRate M R))) atTop (𝓝 1)

/-- The factor 2ν in (52) comes from adding the two positive slopes,
one measured in each direction. -/
theorem gap_ratio (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) (x : Exterior Y W T M R) :
    Tendsto (fun l => (W l 0 - (-x.U l 0)) / (2 * frequency l)) atTop (𝓝 1) := by
  have hw := slope_ratio (H := L) (V := W) (h.length.trans h.margin) h.const_pos.le
    (Eventually.of_forall fun z hz => (h.bound z hz).2)
    (hp.mono fun _ hl => ⟨hl.right, fun z hz => (hl.pos z hz).2⟩)
  have hu := slope_ratio x.positive_length x.nonneg_bound x.bounded x.reversed
  have ht := (hw.add hu).div_const 2
  norm_num at ht
  apply ht.congr'
  filter_upwards with l
  ring

/-- Equation (53) holds eventually. The asymptotic ratio already forces
the decaying mode to be nonzero at all sufficiently large degrees. -/
theorem matching (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) (x : Exterior Y W T M R) :
    ∀ᶠ l in atTop, T l = (1/2 : ℝ) * (x.P l / x.Q l) *
      ((Y l 0 - W l 0) / (W l 0 - (-x.U l 0))) := by
  filter_upwards [hp, x.reversed, x.match_modes, x.legendre.eventually_ne one_ne_zero]
    with l hl hu hm hn
  have hQ : x.Q l ≠ 0 := by
    intro hz
    exact hn (by simp [hz])
  have hw := (hl.pos 0 (left_mem_Icc.mpr (h.length.trans h.margin).le)).2
  have hv := hu.2 0 (left_mem_Icc.mpr x.positive_length.le)
  exact modal_ratio hQ (by linarith) hm

theorem relative_tail (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) (x : Exterior Y W T M R) :
    Relative (flatTail T (flatRate M R)) (fun l => Y l 0 - W l 0) :=
  flat_matching (ratio := fun l => x.P l / x.Q l) (gap := fun l => W l 0 - (-x.U l 0))
    (matching h hp x) x.legendre (gap_ratio h hp x)

/-- Equation (51) without a power-law assumption at the surface. -/
theorem flat_log_rate (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) (x : Exterior Y W T M R) :
    Tendsto (fun l : ℕ => Real.log (T l) / (2 * l)) atTop
      (𝓝 (Real.arcosh (R / M - 1) - Real.log 2)) := by
  obtain ⟨hpos, hrate⟩ := gap_rate h.length (LayerLaplace.integrable h.toMaterial)
    h.nonneg h.mass (Surface.relative h hp)
  exact flat_rate (relative_tail h hp x) hpos hrate

/-- The observable flat radius estimator converges along any diverging
sequence of degrees for a physical exterior of mass M. -/
theorem flat_radius (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) (x : Exterior Y W T M R)
    (hM : 0 < M) (hR : 2 * M < R) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => M * (1 + Real.cosh (Real.log (T (m n)) / (2 * m n) + Real.log 2)))
      atTop (𝓝 R) :=
  flat_recovery (ratio := fun l => x.P l / x.Q l) (gap := fun l => W l 0 - (-x.U l 0))
    hM hR (Surface.estimate h hp) (matching h hp x) x.legendre (gap_ratio h hp x) hm

/-- Equation (52) after normalization by 4ν, and the surface exponent
from Section IX. The case β = 0 includes a step to vacuum. -/
theorem flat_prefactor (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) (x : Exterior Y W T M R)
    {w : ℝ → ℝ} {β c v : ℝ} (hβ : 0 ≤ β) (hw : ContinuousOn w (Icc 0 b))
    (hw0 : w 0 = 4 * Real.pi * R ^ 2 * c / v) (hR : 0 < R) (hc : 0 < c) (hv : 0 < v)
    (hpow : ∀ z ∈ Ioc 0 b, g z = z ^ β * w z) :
    let F := flatTail T (flatRate M R)
    Tendsto (fun l : ℕ => (2 * frequency l) ^ β * F l) atTop
      (𝓝 (4 * Real.pi * R ^ 2 * c / v * Real.Gamma (1 + β))) ∧
    Tendsto (fun l : ℕ => -Real.log (F l) / Real.log (2 * frequency l)) atTop (𝓝 β) :=
  finite_edge_observables h.length hβ hw hw0 hR hc hv hpow
    (Surface.relative h hp) (relative_tail h hp x)

end StellarReconstruction.FlatMatching
