import StellarReconstruction.FluidLayer
import StellarReconstruction.FlatMatching

/-! Theorems 3 and 4. Start from the background equations and positive
slopes on the first fluid phase. There is no assumed surface estimate. -/

noncomputable section
namespace StellarReconstruction.Radii

open FluidLayer Layer Set Filter Topology Sampling RadiusLaws

variable {u v : ℝ → Fluid.State} {g : ℝ → ℝ} {Y W : ℕ → ℝ → ℝ}
  {T : ℕ → ℝ} {a d C M R α : ℝ}

/-- The global AdS exterior ends at z=a, and the surface is at z=0. -/
theorem ads (h : Background u v g d)
    (hx : Surface.Exterior (vacuumK u) (stellarK v g) Y W a d C)
    (hM : 0 < M) (hα : 0 < α) (hR : 0 < R) (hq : 0 < q M α R) (hc : 0 ≤ C)
    (hlen : -a = adsDepth M α R)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => -Real.log (Y (m n) a - W (m n) a) / (2 * m n)) atTop
      (𝓝 (adsDepth M α R)) ∧
    ∀ T : ℝ, 0 < T → 0 < q M α T →
      Tendsto (fun n => -Real.log (Y (m n) a - W (m n) a) / (2 * m n)) atTop
        (𝓝 (adsDepth M α T)) → R = T := by
  obtain ⟨b, D, hd⟩ := coefficients h
  have sub : uIcc 0 d ⊆ uIcc a d := by
    rw [uIcc_of_le h.length.le, uIcc_of_le (hx.outer.trans h.length.le)]
    exact Icc_subset_Icc_left hx.outer
  have hp : ∀ᶠ l in atTop, Pair (vacuumK u) (stellarK v g) (Y l) (W l) (frequency l) d := by
    filter_upwards [hx.solutions] with l hl
    exact ⟨SlopeBound.restrict hl.1 sub, SlopeBound.restrict hl.2.1 sub,
      fun z hz => hl.2.2 z (Icc_subset_Icc_left hx.outer hz)⟩
  exact AdSTransport.radius_by_layer hM hα hR hq (by rwa [zero_sub]) hx.outer
    h.length hc hx.bounded hx.common hx.solutions (Surface.estimate hd hp) hm

/-- Flat radius recovery along an arbitrary sequence of diverging orders.
The leading exterior mode ratio is part of the FlatMatching.Exterior data. -/
theorem flat (h : Background u v g d)
    (hp : ∀ᶠ l in atTop, Pair (vacuumK u) (stellarK v g) (Y l) (W l) (frequency l) d)
    (x : FlatMatching.Exterior Y W T M R) (hM : 0 < M) (hR : 2 * M < R)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => M * (1 + Real.cosh (Real.log (T (m n)) / (2 * m n) + Real.log 2)))
      atTop (𝓝 R) := by
  obtain ⟨_, _, hd⟩ := coefficients h
  exact FlatMatching.flat_radius hd hp x hM hR hm

end StellarReconstruction.Radii
