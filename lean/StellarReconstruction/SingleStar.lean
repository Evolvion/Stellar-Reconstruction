import StellarReconstruction.TransferEnergy
import StellarReconstruction.ModeEndpoints
import StellarReconstruction.AdSData

/-! Theorem 1 for bounded stellar matter. The two exterior entry points
are flat and ads. The proof includes identification of the string and
the explicit reconstruction. It uses no inverse spectral hypothesis,
ordering of the two densities or analyticity of the stellar phases. -/

noncomputable section
namespace StellarReconstruction.SingleStar

open Set Filter Topology Reconstruction Depth PhysicalRecovery TidalMode
  Inverse InverseContinuum TheoremOne Spectral

variable {ι : Type*} {a M L r : ℝ} {p q : Star a M r}

/-- The inverse chart and forcing are obtained from the string alone.
The same initial sphere and forcing apply to the two backgrounds. -/
structure Conclusion (p q : Star a M r) : Prop where
  density : EqOn (string p) (string q) (Ici 0)
  fields : Recovered p.x q.x p.surface q.surface r p.fields q.fields
  linear : ∃ ξ, Chart (string p) ξ ∧
    Duhamel.Solves (B p.x) (D p.x) (forcing (string p) ξ) ∧
    Duhamel.Solves (B q.x) (D q.x) (forcing (string p) ξ) ∧
    ∀ t, 0 ≤ t → B p.x t = B p.x 0 * Real.cosh t + D p.x 0 * Real.sinh t +
      2 * ∫ u in (0 : ℝ)..t, Real.sinh (t - u) * forcing (string p) ξ u

theorem reconstruct (he : EqOn (string p) (string q) (Ici 0)) : Conclusion p q := by
  obtain ⟨ξ, cx, bx⟩ := background_in_depth (reduced p)
  obtain ⟨η, cy, by'⟩ := background_in_depth (reduced q)
  have f := (reduced p).regular
  have eq := common_forcing f.cont f.pos he cx cy
  have bq : Background a (forcing (string p) ξ) q.x :=
    { by' with input := fun t ht => (eq ht).trans (by'.input t ht) }
  have cb : ContinuousOn (forcing (string p) ξ) (Ici 0) := (f.cont.comp cx.cont cx.nonneg).sqrt
  have hp := profile_unique bx bq cb (same_sphere bx bq p.sphere q.sphere)
  exact ⟨he, recover (reduced p) hp (depth_radius_zero p.phases p.coordinate)
    p.represents q.represents p.pressure q.pressure, ξ, cx, linear_system bx,
    linear_system bq, fun _ ht => Duhamel.explicit_formula (linear_system bx) cb ht⟩

/-- Bounded scaled density in each compact depth interval controls the
logarithmic derivative of the individual string off its finitely many jumps. -/
theorem continuum (ep : BoundedEnergy p) (eq : BoundedEnergy q) {ψ : ℝ → ℝ}
    (hp : Response (string p) ψ) (hq : Response (string q) ψ) : Conclusion p q :=
  reconstruct (TransferEnergy.inverse (reduced p).regular (reduced q).regular
    (controlled_star p ep) (controlled_star q eq) hp hq)

theorem samples (ep : BoundedEnergy p) (eq : BoundedEnergy q)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (hs : ∀ i, ∃ w, Slope (string p) (eigenvalue (l i)) w ∧
      Slope (string q) (eigenvalue (l i)) w) : Conclusion p q := by
  obtain ⟨ψ, hp, hq⟩ := Uniqueness.common_response (reduced p).regular (reduced q).regular
    l hl hinj (Sampling.disk_divergence l hl hd) hs
  exact continuum ep eq hp hq

/-- Any finite number of initial even multipoles can be discarded. -/
theorem even_tail (ep : BoundedEnergy p) (eq : BoundedEnergy q) (N : ℕ)
    (hs : ∀ n : ℕ, ∃ w, Slope (string p) (eigenvalue (2 * (n + N + 1))) w ∧
      Slope (string q) (eigenvalue (2 * (n + N + 1))) w) : Conclusion p q := by
  obtain ⟨ψ, hp, hq⟩ := Uniqueness.common_response (reduced p).regular (reduced q).regular
    (fun n => 2 * (n + N + 1)) (by intro n; omega) (by intro i j h; dsimp at h; omega)
    (fun h => Sampling.even_divergence ((summable_nat_add_iff N).mp h)) hs
  exact continuum ep eq hp hq

theorem observations (ep : BoundedEnergy p) (eq : BoundedEnergy q)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ))) (b : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Observed p.x p.τ (l i) (b i) (d i))
    (ey : ∀ i, Observed q.x q.τ (l i) (b i) (d i)) : Conclusion p q := by
  obtain ⟨ψ, hp, hq⟩ := Uniqueness.samples_to_response (reduced p).regular (reduced q).regular
    l hl hinj hd b d (fun i => matches_data p.phases p.coordinate p.active (hl i) (ex i))
    (fun i => matches_data q.phases q.coordinate q.active (hl i) (ey i))
  exact continuum ep eq hp hq

/-- Flat-space Love ratios in a common exterior basis. -/
theorem flat {p q : Star 0 M r} (ep : BoundedEnergy p) (eq : BoundedEnergy q)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (b : ι → FlatData.Modes M r) (d : ι → ℝ)
    (hx : ∀ i, FlatData.Measured p (l i) (b i) (d i))
    (hy : ∀ i, FlatData.Measured q (l i) (b i) (d i)) : Conclusion p q :=
  observations ep eq l hl hinj hd (fun i => FlatData.basis (b i)) d
    (fun i => FlatData.transfer (hl i) (hx i)) (fun i => FlatData.transfer (hl i) (hy i))

/-- The order-two equations and amplitude endpoint data suffice to
supply all differentiability and signs of the exterior columns. -/
theorem flat_modes {p q : Star 0 M r} (ep : BoundedEnergy p) (eq : BoundedEnergy q)
    (hM : 0 < M) (hr : 2 * M < r)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    {P P' Q Q' : ι → ℝ → ℝ}
    (h : ∀ i, ModeEndpoints.PairData (l i) (P i) (P' i) (Q i) (Q' i)) (d : ι → ℝ)
    (hx : ∀ i, FlatData.Measured p (l i) (ModeEndpoints.modes (h i) (hl i) hM hr) (d i))
    (hy : ∀ i, FlatData.Measured q (l i) (ModeEndpoints.modes (h i) (hl i) hM hr) (d i)) :
    Conclusion p q :=
  flat ep eq l hl hinj hd (fun i => ModeEndpoints.modes (h i) (hl i) hM hr) d hx hy

/-- Global AdS boundary data for all positive masses. -/
theorem ads {p q : Star (1 / L ^ 2) M r} (ep : BoundedEnergy p) (eq : BoundedEnergy q)
    (hM : 0 < M) (hL : 0 < L)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ))) (d : ι → ℝ)
    (hx : ∀ i, AdSData.Measured p (l i) (d i))
    (hy : ∀ i, AdSData.Measured q (l i) (d i)) : Conclusion p q :=
  samples ep eq l hl hinj hd (fun i => AdSData.transfer hM hL (hl i) (hx i) (hy i))

end StellarReconstruction.SingleStar
