import StellarReconstruction.Spectral
import StellarReconstruction.WeylSolution
import StellarReconstruction.DepthChart
import StellarReconstruction.String

/-! Composition of the analytic sampling and geometric reconstruction proofs.
The two inputs from inverse string theory are named propositions, passed as
arguments. The stronger proof in Uniqueness.lean removes the forward input. -/

noncomputable section
namespace StellarReconstruction.Inverse

open MeasureTheory Set Filter Topology Reconstruction Depth Spectral WeylSolution

/-- The properties of the stellar string used in the inverse argument. -/
structure Regular (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici 0)
  pos : ∀ z, 0 ≤ z → 0 < f z
  center : Tendsto (fun z => z ^ 2 * f z) atTop (𝓝 (1 / 9))

def Slope (f : ℝ → ℝ) (k u : ℝ) : Prop :=
  ∃ Y P, Decaying f k Y P ∧ -P 0 / Y 0 = u

def Response (f ψ : ℝ → ℝ) : Prop :=
  ∀ k, 0 < k → Slope f k (ψ k)

/-- Forward part of the correspondence needed on this class of strings. -/
def StringRepresentation : Prop :=
  ∀ f, Regular f → ∃ ψ, Response f ψ ∧ Represented ψ

/-- Inverse part, for the full continuum of positive spectral parameters. -/
def StringInjectivity : Prop :=
  ∀ f g ψ, Regular f → Regular g → Response f ψ → Response g ψ →
    f =ᵐ[volume.restrict (Ici 0)] g

variable {ι : Type*} {f g ψ : ℝ → ℝ} {a M r : ℝ} {x y : Profile}

theorem slope_eq {k u : ℝ} (hf : Regular f) (hr : Response f ψ)
    (hk : 0 < k) (hs : Slope f k u) : ψ k = u := by
  obtain ⟨Y, P, hy, ey⟩ := hr k hk
  obtain ⟨Z, Q, hz, ez⟩ := hs
  exact ey.symm.trans ((slope_unique hf.pos hk hy hz).trans ez)

/-- Lemma 1's spectral step. A common sequence of slopes at the same sphere
gives equality on the entire string under the two correspondence inputs. -/
theorem density_from_slopes (rep : StringRepresentation) (inv : StringInjectivity)
    (hf : Regular f) (hg : Regular g)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |Sampling.node (l i)|))
    (hs : ∀ i, ∃ u, Slope f (eigenvalue (l i)) u ∧ Slope g (eigenvalue (l i)) u) :
    EqOn f g (Ici 0) := by
  obtain ⟨ψ₁, hr₁, hb₁⟩ := rep f hf
  obtain ⟨ψ₂, hr₂, hb₂⟩ := rep g hg
  have he : EqOn ψ₁ ψ₂ (Ioi 0) := by
    refine determine hb₁ hb₂ l hl hinj hd ?_
    intro i
    obtain ⟨u, h₁, h₂⟩ := hs i
    have hk := eigenvalue_pos (hl i)
    exact (slope_eq hf hr₁ hk h₁).trans (slope_eq hg hr₂ hk h₂).symm
  have hr : Response g ψ₁ := by
    intro k hk
    rw [he (show k ∈ Ioi (0 : ℝ) from hk)]
    exact hr₂ k hk
  exact DepthChart.eqOn_of_ae hf.cont hg.cont (inv f g ψ₁ hf hg hr₁ hr)

/-- Columns of a common exterior basis at the starting sphere, in (X, Π).
In flat space take the two modes in (16), with the second multiplied by 2.
In AdS use the columns of Φ in (19), dividing the second one by L. -/
structure Basis where
  x₁ : ℝ
  x₂ : ℝ
  p₁ : ℝ
  p₂ : ℝ

def transfer (B : Basis) (d : ℝ) : ℝ :=
  (B.p₁ + d * B.p₂) / (B.x₁ + d * B.x₂)

/-- The unknown normalization of a physical solution can depend on both
the star and the multipole. Its inward derivative is minus the flux. -/
def Matches (f : ℝ → ℝ) (k : ℝ) (B : Basis) (d : ℝ) : Prop :=
  ∃ Y P c, Decaying f k Y P ∧ Y 0 = c * (B.x₁ + d * B.x₂) ∧
    -P 0 = c * (B.p₁ + d * B.p₂)

theorem transfer_slope {k d : ℝ} {B : Basis} (h : Matches f k B d) :
    B.x₁ + d * B.x₂ ≠ 0 ∧ Slope f k (transfer B d) := by
  obtain ⟨Y, P, c, hY, he, hp⟩ := h
  have hn := (hY.pos 0 le_rfl).ne'
  rw [he] at hn
  have hne := mul_ne_zero_iff.mp hn
  refine ⟨hne.2, Y, P, hY, ?_⟩
  rw [hp, he, transfer, mul_div_mul_left _ _ hne.1]

def source (x : Profile) (t : ℝ) : ℝ := x.v t ^ 2 / (x.r t * x.N t)

/-- Equations (22), (24) and (25), reduced background and exterior data.
The coupling is expressed in ξ, without any preassigned inverse chart. -/
structure Candidate (a M r : ℝ) (f : ℝ → ℝ) (x : Profile) : Prop where
  regular : Regular f
  equations : Background a (source x) x
  sphere : Exterior x M r
  coupled : ∀ z, 0 ≤ z → Real.sqrt (f z) = source x (depth f z)

theorem background_in_depth (h : Candidate a M r f x) :
    ∃ ξ, Chart f ξ ∧ Background a (forcing f ξ) x := by
  obtain ⟨ξ, hc⟩ := DepthChart.center_chart h.regular.cont h.regular.pos h.regular.center
  refine ⟨ξ, hc, { h.equations with input := ?_ }⟩
  intro t ht
  rw [forcing, h.coupled (ξ t) (hc.nonneg ht), hc.inverse t ht]
  rfl

/-- From sampled exterior data to agreement at every finite physical depth.
The proof never assumes a common string, common forcing or common inverse chart. -/
theorem unique_from_nodes (rep : StringRepresentation) (inv : StringInjectivity)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |Sampling.node (l i)|))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : SameProfile x y := by
  have he := density_from_slopes rep inv hx.regular hy.regular l hl hinj hd
    (fun i => ⟨_, (transfer_slope (ex i)).2, (transfer_slope (ey i)).2⟩)
  obtain ⟨ξ, cx, bx⟩ := background_in_depth hx
  obtain ⟨η, cy, by'⟩ := background_in_depth hy
  exact unique_from_string hx.regular.cont hx.regular.pos he cx cy bx by' hx.sphere hy.sphere

/-- The divergent reciprocal-sum condition (3) for distinct degrees. -/
theorem single_star (rep : StringRepresentation) (inv : StringInjectivity)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : SameProfile x y :=
  unique_from_nodes rep inv hx hy l hl hinj (Sampling.disk_divergence l hl hd) B d ex ey

/-- Direct even-degree corollary including the stellar surface. -/
theorem even_star (rep : StringRepresentation) (inv : StringInjectivity)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    {s t : ℝ} (sx : Surface x s) (sy : Surface y t) (B : ℕ → Basis) (d : ℕ → ℝ)
    (ex : ∀ n : ℕ, Matches f (eigenvalue (2 * (n + 1))) (B n) (d n))
    (ey : ∀ n : ℕ, Matches g (eigenvalue (2 * (n + 1))) (B n) (d n)) :
    SameProfile x y ∧ s = t ∧ x.r s = y.r t := by
  have he := unique_from_nodes rep inv hx hy (fun n => 2 * (n + 1)) (by intro n; omega)
    (by intro i j h; dsimp at h; omega) Sampling.even_divergence B d ex ey
  exact ⟨he, surface_unique he sx sy⟩

end StellarReconstruction.Inverse
