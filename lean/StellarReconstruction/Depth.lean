import StellarReconstruction.Reconstruction

/-! The string is given in its own coordinate ξ. Two candidate stars may
use different inverse charts, so common forcing is a conclusion here. -/

noncomputable section
namespace StellarReconstruction.Depth

open Set Reconstruction

def depth (f : ℝ → ℝ) (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, Real.sqrt (f u)

/-- Equation (24) has at most one inverse on the physical half-line. -/
theorem depth_increasing {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hp : ∀ u, 0 ≤ u → 0 < f u) : StrictMonoOn (depth f) (Ici 0) := by
  intro u hu v _ huv
  have h₀ : 0 ≤ u := hu
  have hf := hc.sqrt
  have sub : Icc u v ⊆ Ici 0 := (Icc_subset_Ici_iff huv.le).mpr h₀
  have left : uIcc 0 u ⊆ Ici 0 := by
    rw [uIcc_of_le h₀]
    exact Icc_subset_Ici_self
  have right : uIcc u v ⊆ Ici 0 := by rwa [uIcc_of_le huv.le]
  have pos := intervalIntegral.integral_pos huv (hf.mono sub)
    (fun _ _ => Real.sqrt_nonneg _) ⟨u, left_mem_Icc.mpr huv.le, Real.sqrt_pos.2 (hp u h₀)⟩
  unfold depth
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.mono left).intervalIntegrable (hf.mono right).intervalIntegrable]
  exact lt_add_of_pos_right _ pos

/-- A chart from depth back to the original string coordinate. -/
structure Chart (f ξ : ℝ → ℝ) : Prop where
  cont : ContinuousOn ξ (Ici 0)
  nonneg : MapsTo ξ (Ici 0) (Ici 0)
  inverse : ∀ t, 0 ≤ t → depth f (ξ t) = t

def forcing (f ξ : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (f (ξ t))

variable {f g ξ η : ℝ → ℝ} {a : ℝ} {x y : Profile}

theorem common_forcing (hf : ContinuousOn f (Ici 0)) (hp : ∀ z, 0 ≤ z → 0 < f z)
    (he : EqOn f g (Ici 0)) (hx : Chart f ξ) (hy : Chart g η) :
    EqOn (forcing f ξ) (forcing g η) (Ici 0) := by
  intro t ht
  have inc : uIcc 0 (η t) ⊆ Ici 0 := by
    rw [uIcc_of_le (hy.nonneg ht)]
    exact Icc_subset_Ici_self
  have hd : depth f (η t) = depth g (η t) := by
    apply intervalIntegral.integral_congr
    exact fun z hz => congrArg Real.sqrt (he (inc hz))
  have hz : ξ t = η t := (depth_increasing hf hp).injOn (hx.nonneg ht) (hy.nonneg ht)
    ((hx.inverse t ht).trans (hd.trans (hy.inverse t ht)).symm)
  unfold forcing
  rw [hz, he (hy.nonneg ht)]

/-- Exterior data needed at the initial sphere. The lapse normalization is N = h. -/
structure Exterior (x : Profile) (M r : ℝ) : Prop where
  radius : x.r 0 = r
  mass : x.m 0 = M
  pressure : x.p 0 = 0
  clock : x.N 0 = x.h 0

theorem same_sphere {M r : ℝ} (hx : Background a f x) (hy : Background a g y)
    (ex : Exterior x M r) (ey : Exterior y M r) : SameSphere x y := by
  have hh : x.h 0 = y.h 0 := by
    apply (sq_eq_sq₀ (hx.metric 0 le_rfl).le (hy.metric 0 le_rfl).le).mp
    rw [hx.radial 0 le_rfl, hy.radial 0 le_rfl, ex.radius, ey.radius, ex.mass, ey.mass]
  refine ⟨ex.radius.trans ey.radius.symm, by rw [ex.clock, ey.clock, hh], hh, ?_⟩
  apply mul_left_cancel₀ (hx.metric 0 le_rfl).ne'
  rw [hx.hydro 0 le_rfl, hh, hy.hydro 0 le_rfl, ex.radius, ey.radius,
    ex.pressure, ey.pressure, ex.mass, ey.mass]

/-- Geometric injectivity from agreement of two string densities on ξ ≥ 0.
The string identification from discrete tidal data is a separate step. -/
theorem unique_from_string {M r : ℝ} (hf : ContinuousOn f (Ici 0))
    (hp : ∀ z, 0 ≤ z → 0 < f z) (he : EqOn f g (Ici 0))
    (cx : Chart f ξ) (cy : Chart g η)
    (hx : Background a (forcing f ξ) x) (hy : Background a (forcing g η) y)
    (ex : Exterior x M r) (ey : Exterior y M r) : SameProfile x y := by
  have eq := common_forcing hf hp he cx cy
  have hy' : Background a (forcing f ξ) y :=
    { hy with input := fun t ht => (eq ht).trans (hy.input t ht) }
  have hb : ContinuousOn (forcing f ξ) (Ici 0) := (hf.comp cx.cont cx.nonneg).sqrt
  exact profile_unique hx hy' hb (same_sphere hx hy ex ey)

end StellarReconstruction.Depth
