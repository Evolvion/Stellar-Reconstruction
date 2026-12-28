import StellarReconstruction.TidalMode
import StellarReconstruction.IntegralInverse
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Theorem 1 with the phase and mode equations as input. The first
result takes the general inverse theorem as a hypothesis. The other
two results treat restricted classes without that hypothesis. -/

noncomputable section
namespace StellarReconstruction.PhysicalRecovery

open Set Filter Topology Reconstruction Areal BackgroundFlow Inverse TidalMode
  TheoremOne Spectral IntegralInverse

/-- All data for one background, with reference radius r. -/
structure Star (a M r : ℝ) where
  x : Profile
  fields : Fields
  surface : ℝ
  τ : ℝ → ℝ
  E : ℝ → ℝ
  S : Set ℝ
  N₀ : ℝ
  γ : ℝ
  phases : Phases a x E S
  coordinate : Coordinate x τ N₀ γ
  active : ∀ t, 0 ≤ t → 0 < x.m t ∨ 0 < x.p t
  sphere : Depth.Exterior x M r
  represents : Represents x r fields
  pressure : Surface x surface

variable {ι : Type*} {a M r : ℝ} (p q : Star a M r)

def string (p : Star a M r) := density p.x p.τ

theorem reduced : Candidate a M r (string p) p.x :=
  candidate p.phases p.coordinate p.active p.sphere

/-- The measured mode may be independently normalized at each degree. -/
theorem single_star (inv : StringInjectivity)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Observed p.x p.τ (l i) (B i) (d i))
    (ey : ∀ i, Observed q.x q.τ (l i) (B i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields :=
  TheoremOne.single_star inv (reduced p) (reduced q)
    (depth_radius_zero p.phases p.coordinate) p.represents q.represents p.pressure q.pressure
    l hl hinj hd B d
    (fun i => matches_data p.phases p.coordinate p.active (hl i) (ex i))
    (fun i => matches_data q.phases q.coordinate q.active (hl i) (ey i))

/-- The sum of reciprocal degrees need not diverge in this case. -/
theorem ordered (ho : OrderedPrimitives (string p) (string q))
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hu : ∀ n : ℕ, ∃ i, n ≤ l i)
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Observed p.x p.τ (l i) (B i) (d i))
    (ey : ∀ i, Observed q.x q.τ (l i) (B i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields :=
  IntegralInverse.single_star ho (reduced p) (reduced q)
    (depth_radius_zero p.phases p.coordinate) p.represents q.represents p.pressure q.pressure
    l hu B d
    (fun i => matches_data p.phases p.coordinate p.active (hl i) (ex i))
    (fun i => matches_data q.phases q.coordinate q.active (hl i) (ey i))

/-- A condition on each string separately. At a phase boundary the
analytic function only has to agree on the side toward the center. -/
def RightAnalytic (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ F : ℝ → ℝ, AnalyticAt ℝ F a ∧ f =ᶠ[𝓝[≥] a] F

theorem local_order {f g : ℝ → ℝ} (hf : RightAnalytic f) (hg : RightAnalytic g) :
    InitialInterval.Nonoscillatory f g := by
  intro t ht
  obtain ⟨F, hF, ef⟩ := hf t ht
  obtain ⟨G, hG, eg⟩ := hg t ht
  have he : (∀ᶠ z in 𝓝[≥] t, g z ≤ f z) ∨ ∀ᶠ z in 𝓝[≥] t, f z ≤ g z := by
    by_cases hz : ∀ᶠ z in 𝓝 t, (F - G) z = 0
    · left
      filter_upwards [ef, eg, hz.filter_mono nhdsWithin_le_nhds] with z h1 h2 h3
      rw [h1, h2, sub_eq_zero.mp (show F z - G z = 0 from h3)]
    obtain ⟨n, w, hw, hn, eq⟩ := (hF.sub hG).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    rcases hn.lt_or_gt with hneg | hpos
    · right
      filter_upwards [ef, eg, eq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
        (hw.continuousAt.eventually (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds]
          with z h1 h2 h3 hz' h4
      rw [h1, h2, ← sub_nonpos]
      change F z - G z = (z - t)^n * w z at h3
      rw [h3]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.mpr hz') _) (le_of_lt h4)
    left
    filter_upwards [ef, eg, eq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (hw.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds]
        with z h1 h2 h3 hz' h4
    rw [h1, h2, ← sub_nonneg]
    change F z - G z = (z - t)^n * w z at h3
    rw [h3]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hz') _) (le_of_lt h4)
  rcases he with h | h
  · obtain ⟨b, hb, hi⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp h
    exact ⟨b, hb, Or.inl (fun _ hz => hi hz)⟩
  obtain ⟨b, hb, hi⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp h
  exact ⟨b, hb, Or.inr (fun _ hz => hi hz)⟩

theorem analytic (hf : RightAnalytic (string p)) (hg : RightAnalytic (string q))
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hu : ∀ n : ℕ, ∃ i, n ≤ l i)
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Observed p.x p.τ (l i) (B i) (d i))
    (ey : ∀ i, Observed q.x q.τ (l i) (B i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields :=
  ordered p q (of_nonoscillatory (reduced p).regular (reduced q).regular (local_order hf hg))
    l hl hu B d ex ey

end StellarReconstruction.PhysicalRecovery
