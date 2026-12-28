import StellarReconstruction.Fluid

/-! Section VII. The two trajectories lie in a compact subset of the
half-space v > 0. This yields a single constant controlling the
vacuum vector field, the matter coefficient, and the smooth part of K. -/

noncomputable section
namespace StellarReconstruction.FluidBounds

open Fluid Set

/-- The factor 1/v is smooth on the open half-space v > 0. -/
theorem smooth_K : ContDiffOn ℝ 1 K₀ {x : State | 0 < x.2.1} := by
  unfold K₀
  fun_prop (disch := intro x hx; exact (show 0 < x.2.1 from hx).ne')

/-- Uniform estimates on two surface trajectories for the derivation of (45). -/
theorem bounds {u v : ℝ → State} {d : ℝ} (hd : 0 < d)
    (hu : ContinuousOn u (Icc 0 d)) (hv : ContinuousOn v (Icc 0 d))
    (hp : ∀ z ∈ Icc 0 d, 0 < (u z).2.1 ∧ 0 < (v z).2.1) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ Icc 0 d,
      ‖F (u z) - F (v z)‖ ≤ L * ‖u z - v z‖ ∧ ‖G (v z)‖ ≤ L ∧
      |K₀ (u z) - K₀ (v z)| ≤ L * ‖u z - v z‖ ∧
      |K₀ (u z)| ≤ L ∧ |K₀ (v z)| ≤ L := by
  let S := (u '' Icc 0 d) ∪ (v '' Icc 0 d)
  have hc : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hu).union (isCompact_Icc.image_of_continuousOn hv)
  have hs : S ⊆ {x : State | 0 < x.2.1} := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact (hp z hz).1
    · exact (hp z hz).2
  have hcv : Convex ℝ {x : State | 0 < x.2.1} :=
    convex_halfSpace_gt (f := fun x : State => x.2.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hf : ContDiff ℝ 1 F := by unfold F; fun_prop
  obtain ⟨A, hA⟩ := hf.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact hc
  obtain ⟨B, hB⟩ := ((smooth_K.locallyLipschitzOn hcv).mono hs)
    |>.exists_lipschitzOnWith_of_compact hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn continuous_G.continuousOn
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn (smooth_K.continuousOn.mono hs)
  let L : ℝ := d + A + B + |C| + |D|
  have hLA : (A : ℝ) ≤ L := by unfold L; linarith [B.coe_nonneg, abs_nonneg C, abs_nonneg D]
  have hLB : (B : ℝ) ≤ L := by unfold L; linarith [A.coe_nonneg, abs_nonneg C, abs_nonneg D]
  have hLC : C ≤ L := by unfold L; linarith [A.coe_nonneg, B.coe_nonneg, le_abs_self C, abs_nonneg D]
  have hLD : D ≤ L := by unfold L; linarith [A.coe_nonneg, B.coe_nonneg, le_abs_self D, abs_nonneg C]
  refine ⟨L, by unfold L; positivity, ?_⟩
  intro z hz
  have huz : u z ∈ S := Or.inl ⟨z, hz, rfl⟩
  have hvz : v z ∈ S := Or.inr ⟨z, hz, rfl⟩
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ⟨(hA.norm_sub_le huz hvz).trans (mul_le_mul_of_nonneg_right hLA (norm_nonneg _)),
    (hC _ hvz).trans hLC,
    (hB.norm_sub_le huz hvz).trans (mul_le_mul_of_nonneg_right hLB (norm_nonneg _)),
    (hD _ huz).trans hLD, (hD _ hvz).trans hLD⟩

end StellarReconstruction.FluidBounds
