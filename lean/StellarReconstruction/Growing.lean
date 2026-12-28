import StellarReconstruction.Inverse

/-! Initial value data for the increasing solution used in reduction of order. -/

noncomputable section
namespace StellarReconstruction.Growing

open Set

structure Solution (q U V : ℝ → ℝ) : Prop where
  contU : ContinuousOn U (Ici 0)
  contV : ContinuousOn V (Ici 0)
  dU : ∀ x, 0 < x → HasDerivAt U (V x) x
  dV : ∀ x, 0 < x → HasDerivAt V (q x * U x) x
  lowU : ∀ x, 0 ≤ x → 1 + x ≤ U x
  lowV : ∀ x, 0 ≤ x → 1 ≤ V x

open Filter Topology

/-- On the regular tail, V' dominates a positive multiple of 1/x.
The reduction-of-order solution can therefore decay all the way to the center. -/
theorem derivative_tends_to_infinity {f U V : ℝ → ℝ} {k : ℝ}
    (hf : Inverse.Regular f) (hk : 0 < k) (h : Solution (fun x => k * f x) U V) :
    Tendsto V atTop atTop := by
  let c := k / 18
  have hc : 0 < c := by unfold c; positivity
  have he : ∀ᶠ x in atTop, 1 / 18 ≤ x ^ 2 * f x := hf.center.eventually_const_le (by norm_num)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop 0))
  have bp := (hb b le_rfl).2
  let G := fun x => V x - c * Real.log x
  have hG : MonotoneOn G (Ici b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => k * f x * U x - c * x⁻¹) (convex_Ici b) ?_ ?_ ?_
    · exact (h.contV.mono (Ici_subset_Ici.mpr bp.le)).sub
        (continuousOn_const.mul (Real.continuousOn_log.mono
          (fun x hx => (bp.trans_le hx).ne')))
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      have xpos := bp.trans hx
      exact ((h.dV x xpos).sub ((Real.hasDerivAt_log xpos.ne').const_mul c)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      obtain ⟨hl, xp⟩ := hb x hx.le
      rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ xp]
      have hfx := hf.pos x xp.le
      have hu : x ≤ U x := by linarith [h.lowU x xp.le]
      have h1 := mul_le_mul_of_nonneg_left hu (mul_pos (mul_pos hk hfx) xp).le
      unfold c
      nlinarith only [h1, mul_le_mul_of_nonneg_left hl hk.le]
  have htop : Tendsto (fun x => G b + c * Real.log x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.const_mul_atTop hc)
  apply tendsto_atTop_mono' _ _ htop
  filter_upwards [eventually_ge_atTop b] with x hx
  have hi := hG (mem_Ici.mpr le_rfl) hx hx
  exact le_sub_iff_add_le.mp hi

end StellarReconstruction.Growing
