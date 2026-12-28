import StellarReconstruction.InitialInterval
import StellarReconstruction.Areal
import StellarReconstruction.Background

/-! Theorem 1. Exterior observations, recovery at positive radius, and
the center and density traces. The parameters s and t are the two
putative surface depths, r is the fixed exterior reference radius. -/

noncomputable section
namespace StellarReconstruction.TheoremOne

open Inverse Reconstruction Areal Set Filter Topology Spectral

variable {ι : Type*} {f g : ℝ → ℝ} {a M r s t : ℝ} {x y : Profile} {X Y : Fields}

structure Recovered (x y : Profile) (s t r : ℝ) (X Y : Fields) : Prop where
  profiles : SameProfile x y
  depth : s = t
  radius : x.r s = y.r t
  fields : Agreement r X Y

theorem recover (hx : Candidate a M r f x) (h : SameProfile x y)
    (hc : Tendsto x.r atTop (𝓝 0)) (ru : Represents x r X) (rv : Represents y r Y)
    (sx : Surface x s) (sy : Surface y t) : Recovered x y s t r X Y :=
  ⟨h, (surface_unique h sx sy).1, (surface_unique h sx sy).2,
    fields_unique hx.equations h hc hx.sphere.radius ru rv⟩

/-- General theorem for the reduced model. The only spectral input is the
inverse string theorem for agreement of responses on the full positive axis. -/
theorem single_star (inv : StringInjectivity)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    (hc : Tendsto x.r atTop (𝓝 0)) (ru : Represents x r X) (rv : Represents y r Y)
    (sx : Surface x s) (sy : Surface y t)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : Recovered x y s t r X Y :=
  recover hx (Uniqueness.single_star inv hx hy l hl hinj hd B d ex ey) hc ru rv sx sy

/-- A special case that also checks the inverse step within Lean.
The extra hypothesis is local one-sided ordering of the difference
of the two string densities immediately to the right of each point. -/
theorem nonoscillatory (ho : InitialInterval.Nonoscillatory f g)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    (hc : Tendsto x.r atTop (𝓝 0)) (ru : Represents x r X) (rv : Represents y r Y)
    (sx : Surface x s) (sy : Surface y t)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : Recovered x y s t r X Y := by
  obtain ⟨ψ, hp, hq⟩ := Uniqueness.samples_to_response hx.regular hy.regular l hl hinj hd B d ex ey
  have he := InitialInterval.injective_of_nonoscillatory hx.regular hy.regular hp hq ho
  obtain ⟨ξ, cx, bx⟩ := background_in_depth hx
  obtain ⟨η, cy, by'⟩ := background_in_depth hy
  exact recover hx (Depth.unique_from_string hx.regular.cont hx.regular.pos he cx cy bx by'
    hx.sphere hy.sphere) hc ru rv sx sy

/-- Entry point before the continuous depth equations have been established.
No equality between string densities or trajectories is an input. -/
theorem from_phases (inv : StringInjectivity)
    {E₁ E₂ τ₁ τ₂ : ℝ → ℝ} {S₁ S₂ : Set ℝ} {N₁ N₂ γ₁ γ₂ : ℝ}
    (h₁ : BackgroundFlow.Phases a x E₁ S₁) (h₂ : BackgroundFlow.Phases a y E₂ S₂)
    (c₁ : BackgroundFlow.Coordinate x τ₁ N₁ γ₁)
    (c₂ : BackgroundFlow.Coordinate y τ₂ N₂ γ₂)
    (a₁ : ∀ t, 0 ≤ t → 0 < x.m t ∨ 0 < x.p t)
    (a₂ : ∀ t, 0 ≤ t → 0 < y.m t ∨ 0 < y.p t)
    (b₁ : Depth.Exterior x M r) (b₂ : Depth.Exterior y M r)
    (hc : Tendsto x.r atTop (𝓝 0)) (ru : Represents x r X) (rv : Represents y r Y)
    (sx : Surface x s) (sy : Surface y t)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches (BackgroundFlow.density x τ₁) (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches (BackgroundFlow.density y τ₂) (eigenvalue (l i)) (B i) (d i)) :
    Recovered x y s t r X Y :=
  single_star inv (BackgroundFlow.candidate h₁ c₁ a₁ b₁) (BackgroundFlow.candidate h₂ c₂ a₂ b₂)
    hc ru rv sx sy l hl hinj hd B d ex ey

end StellarReconstruction.TheoremOne
