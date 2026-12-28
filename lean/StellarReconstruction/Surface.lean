import StellarReconstruction.LayerIdentity
import StellarReconstruction.LayerExponent
import StellarReconstruction.LayerLaplace
import StellarReconstruction.LayerSource

/-! Equations (42) and (43) from the fluid coefficient estimate (45)
and two positive Riccati solutions on a slightly longer interval. -/

noncomputable section
namespace StellarReconstruction.Surface

open Set Filter Topology MeasureTheory Layer LayerSource RadiusLaws Sampling Attenuation

variable {g K L : ℝ → ℝ} {Y W : ℕ → ℝ → ℝ} {b d C : ℝ}

/-- The source estimate is relative even for a density flat to all orders. -/
theorem relative (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) :
    Relative (fun l => Y l 0 - W l 0)
      (fun l => 2 * frequency l * laplace g b (2 * frequency l)) := by
  obtain ⟨A, ha, he⟩ := LayerExponent.estimate h
  apply LayerLaplace.relative h.toMaterial (factor_pos h ha)
    (E := fun l => endpoint K (Y l) (W l) (frequency l) b)
    (F := fun l => source K L (Y l) (W l) (frequency l))
  filter_upwards [hp, frequency_top.eventually (eventually_ge_atTop A)] with l hl hn
  obtain ⟨hi, hi'⟩ := LayerIdentity.identity h hl
  have bounds := he _ _ _ hn hl
  obtain ⟨hy, hw, herr⟩ := bounds b (right_mem_Icc.mpr h.length.le)
  exact ⟨hi, endpoint_bound h ha hn hy hw herr, fun z hz =>
    source_bound h ha hn hz (bounds z hz).2.1 (bounds z hz).2.2, hi'⟩

theorem estimate (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) :
    SurfaceEstimate (fun l => Y l 0 - W l 0) :=
  ⟨g, b, h.length, LayerLaplace.integrable h.toMaterial,
    h.nonneg, h.mass, relative h hp⟩

/-- Quantitative version of (42), including a possible mismatch at depth b. -/
theorem error_rate (h : LayerData g K L b d C)
    (hp : ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d) :
    ∃ B : ℝ, ∀ᶠ l in atTop,
      |(Y l 0 - W l 0) / (2 * frequency l * laplace g b (2 * frequency l)) - 1| ≤
        B / frequency l := by
  obtain ⟨A, ha, he⟩ := LayerExponent.estimate h
  let D := errorFactor A C b
  refine ⟨(D / cumulative g b + 2 * D) / 2, ?_⟩
  filter_upwards [hp, frequency_top.eventually (eventually_ge_atTop A)] with l hl hn
  obtain ⟨hi, hi'⟩ := LayerIdentity.identity h hl
  have bounds := he _ _ _ hn hl
  obtain ⟨hy, hw, herr⟩ := bounds b (right_mem_Icc.mpr h.length.le)
  have hv := (zero_lt_one.trans_le ha).trans_le hn
  have hh := LayerLaplace.error_bound h.toMaterial
    (by positivity : 0 < 2 * frequency l) (factor_pos h ha) hi
    (endpoint_bound h ha hn hy hw herr)
    (fun z hz => source_bound h ha hn hz (bounds z hz).2.1 (bounds z hz).2.2) hi'
  exact hh.trans (le_of_eq (by unfold D; ring))

/-- The gap at the inner edge of the exterior and its response at infinity
are computed from the same functions, with the surface at z = 0. -/
structure Exterior (K L : ℝ → ℝ) (Y W : ℕ → ℝ → ℝ) (a d C : ℝ) : Prop where
  outer : a ≤ 0
  bounded : ∀ᵐ z, z ∈ Icc a d → |K z| ≤ C ∧ |L z| ≤ C
  common : ∀ᵐ z, z ∈ Icc a 0 → K z = L z
  solutions : ∀ᶠ l in atTop, Riccati K (frequency l ^ 2) a d (Y l) ∧
    Riccati L (frequency l ^ 2) a d (W l) ∧ (∀ z ∈ Icc a d, 0 < Y l z ∧ 0 < W l z)

variable {a M R α : ℝ}

theorem restrict_pair (h : LayerData g K L b d C) (hx : Exterior K L Y W a d C) :
    ∀ᶠ l in atTop, Pair K L (Y l) (W l) (frequency l) d := by
  have hd := h.length.trans h.margin
  have sub : uIcc 0 d ⊆ uIcc a d := by
    rw [uIcc_of_le hd.le, uIcc_of_le (hx.outer.trans hd.le)]
    exact Icc_subset_Icc_left hx.outer
  filter_upwards [hx.solutions] with l hl
  exact ⟨SlopeBound.restrict hl.1 sub,
    SlopeBound.restrict hl.2.1 sub,
    fun z hz => hl.2.2 z (Icc_subset_Icc_left hx.outer hz)⟩

/-- Theorem 3, from coefficient control (45), positive Riccati flows, and
the geometric depth (48), including uniqueness of the recovered radius. -/
theorem ads_radius (h : LayerData g K L b d C) (hx : Exterior K L Y W a d C)
    (hM : 0 < M) (hα : 0 < α) (hR : 0 < R) (hq : 0 < q M α R)
    (hlen : -a = adsDepth M α R)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => -Real.log (Y (m n) a - W (m n) a) / (2 * m n)) atTop
      (𝓝 (adsDepth M α R)) ∧
    ∀ T : ℝ, 0 < T → 0 < q M α T →
      Tendsto (fun n => -Real.log (Y (m n) a - W (m n) a) / (2 * m n)) atTop
        (𝓝 (adsDepth M α T)) → R = T :=
  AdSTransport.radius_by_layer hM hα hR hq (by rwa [zero_sub]) hx.outer
    (h.length.trans h.margin) h.const_pos.le hx.bounded hx.common hx.solutions
    (estimate h (restrict_pair h hx)) hm

/-- AdS surface prefactor and logarithmic exponent, including a step at β = 0. -/
theorem ads_prefactor (h : LayerData g K L b d C) (hx : Exterior K L Y W a d C)
    {w : ℝ → ℝ} {β c v : ℝ} (hβ : 0 ≤ β) (hw : ContinuousOn w (Icc 0 b))
    (hw0 : w 0 = 4 * Real.pi * R ^ 2 * c / v) (hR : 0 < R) (hc : 0 < c) (hv : 0 < v)
    (hpow : ∀ z ∈ Ioc 0 b, g z = z ^ β * w z) :
    let F := adsTail (fun l => Y l a - W l a) (-a)
    Tendsto (fun l : ℕ => (2 * frequency l) ^ β * F l) atTop
      (𝓝 (4 * Real.pi * R ^ 2 * c / v * Real.Gamma (1 + β))) ∧
    Tendsto (fun l : ℕ => -Real.log (F l) / Real.log (2 * frequency l)) atTop (𝓝 β) := by
  have hr := AdSTransport.relative_from_layer hx.outer (h.length.trans h.margin)
    h.const_pos.le hx.bounded hx.common hx.solutions
  rw [zero_sub] at hr
  exact finite_edge_observables h.length hβ hw hw0 hR hc hv hpow
    (relative h (restrict_pair h hx)) hr

end StellarReconstruction.Surface
