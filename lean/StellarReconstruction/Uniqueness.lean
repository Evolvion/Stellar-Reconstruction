import StellarReconstruction.Direct
import StellarReconstruction.Principal
import StellarReconstruction.Volterra

/-! Theorem 1 in the reduced stellar model. The only spectral input for
the geometric conclusion is injectivity for full continuous response data.
This path constructs the forward solutions and uses real energy identities.
It does not require the complete Bernstein representation. -/

noncomputable section
namespace StellarReconstruction.Uniqueness

open Inverse Reconstruction Depth Set Spectral Sampling

variable {ι : Type*} {f g : ℝ → ℝ} {a M r : ℝ} {x y : Profile}

/-- Existence at every positive spectral parameter from the regular string
conditions, via a growing solution and reduction of order. -/
theorem exists_response (hf : Regular f) : ∃ ψ, Response f ψ := by
  have he : ∀ k : ℝ, ∃ u, 0 < k → Slope f k u := by
    intro k
    by_cases hk : 0 < k
    · obtain ⟨U, V, h⟩ := Volterra.exists_growing
        (continuousOn_const.mul hf.cont) (fun z hz => mul_pos hk (hf.pos z hz))
      obtain ⟨Y, P, hy⟩ := Principal.exists_decaying hf hk h
        (Growing.derivative_tends_to_infinity hf hk h)
      exact ⟨-P 0 / Y 0, fun _ => ⟨Y, P, hy, rfl⟩⟩
    exact ⟨0, fun hk' => (hk hk').elim⟩
  choose ψ hψ using he
  exact ⟨ψ, hψ⟩

/-- All positive-parameter responses coincide. No spectral correspondence
is among the hypotheses. Each sample has an independent normalization. -/
theorem common_response (hf : Regular f) (hg : Regular g)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |node (l i)|))
    (hs : ∀ i, ∃ u, Slope f (eigenvalue (l i)) u ∧ Slope g (eigenvalue (l i)) u) :
    ∃ ψ, Response f ψ ∧ Response g ψ := by
  obtain ⟨ψ, hψ⟩ := exists_response hf
  obtain ⟨φ, hφ⟩ := exists_response hg
  have he := Direct.determine_response hf hg hψ hφ l hl hinj hd hs
  refine ⟨ψ, hψ, fun k hk => ?_⟩
  rw [he (show k ∈ Ioi (0 : ℝ) from hk)]
  exact hφ k hk

theorem samples_to_response (hf : Regular f) (hg : Regular g)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) :
    ∃ ψ, Response f ψ ∧ Response g ψ :=
  common_response hf hg l hl hinj (disk_divergence l hl hd)
    (fun i => ⟨_, (transfer_slope (ex i)).2, (transfer_slope (ey i)).2⟩)

/-- From sampled exterior data to agreement at every finite physical depth.
The proof never assumes a common string, common forcing or common inverse chart. -/
theorem unique_from_nodes (inv : StringInjectivity)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |Sampling.node (l i)|))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : SameProfile x y := by
  obtain ⟨ψ, hp, hq⟩ := common_response hx.regular hy.regular l hl hinj hd
    (fun i => ⟨_, (transfer_slope (ex i)).2, (transfer_slope (ey i)).2⟩)
  have he := DepthChart.eqOn_of_ae hx.regular.cont hy.regular.cont
    (inv f g ψ hx.regular hy.regular hp hq)
  obtain ⟨ξ, cx, bx⟩ := background_in_depth hx
  obtain ⟨η, cy, by'⟩ := background_in_depth hy
  exact unique_from_string hx.regular.cont hx.regular.pos he cx cy bx by' hx.sphere hy.sphere

/-- The divergent reciprocal-sum condition (3) for distinct degrees. -/
theorem single_star (inv : StringInjectivity)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : SameProfile x y :=
  unique_from_nodes inv hx hy l hl hinj (Sampling.disk_divergence l hl hd) B d ex ey

/-- Direct even-degree corollary including the stellar surface. -/
theorem even_star (inv : StringInjectivity)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    {s t : ℝ} (sx : Surface x s) (sy : Surface y t) (B : ℕ → Basis) (d : ℕ → ℝ)
    (ex : ∀ n : ℕ, Matches f (eigenvalue (2 * (n + 1))) (B n) (d n))
    (ey : ∀ n : ℕ, Matches g (eigenvalue (2 * (n + 1))) (B n) (d n)) :
    SameProfile x y ∧ s = t ∧ x.r s = y.r t := by
  have he := unique_from_nodes inv hx hy (fun n => 2 * (n + 1)) (by intro n; omega)
    (by intro i j h; dsimp at h; omega) Sampling.even_divergence B d ex ey
  exact ⟨he, surface_unique he sx sy⟩

end StellarReconstruction.Uniqueness
