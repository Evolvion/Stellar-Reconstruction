import StellarReconstruction.Layer

/-! Section VII, equation (45). A short interval suffices for the
matter comparison. Estimating at a point of maximal separation keeps
the bound proportional to the accumulated forcing, even at a flat edge. -/

noncomputable section
namespace StellarReconstruction.LayerState

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Compare the vacuum state u with the matter state v along the two
trajectories. The Lipschitz and forcing bounds are only used there. -/
theorem estimate {g : ℝ → ℝ} {b L : ℝ} {u v : ℝ → E} {F G : E → E}
    (hb : 0 < b) (hl : 0 < L) (hs : 2 * L * b ≤ 1) (hg : ContinuousOn g (Icc 0 b))
    (hn : ∀ z ∈ Icc 0 b, 0 ≤ g z) (hu : ContinuousOn u (Icc 0 b))
    (hv : ContinuousOn v (Icc 0 b)) (he : u 0 = v 0)
    (du : ∀ z ∈ Ioo 0 b, HasDerivAt u (F (u z)) z)
    (dv : ∀ z ∈ Ioo 0 b, HasDerivAt v (F (v z) + g z • G (v z)) z)
    (hf : Continuous F) (hG : Continuous G)
    (hLip : ∀ z ∈ Icc 0 b, ‖F (u z) - F (v z)‖ ≤ L * ‖u z - v z‖)
    (hBd : ∀ z ∈ Icc 0 b, ‖G (v z)‖ ≤ L) :
    ∀ z ∈ Icc 0 b, ‖u z - v z‖ ≤ 2 * L * Layer.cumulative g z := by
  intro z hz
  let d := fun x => F (u x) - (F (v x) + g x • G (v x))
  have cd : ContinuousOn d (Icc 0 b) :=
    (hf.comp_continuousOn hu).sub
      ((hf.comp_continuousOn hv).add (hg.smul (hG.comp_continuousOn hv)))
  have cc := (hu.sub hv).norm
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz.1)
    (cc.mono (Icc_subset_Icc_right hz.2))
  have ht' := ht.2.trans hz.2
  have sub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht'
  have sub' : uIcc 0 t ⊆ Icc 0 b := by rwa [uIcc_of_le ht.1]
  have integ : (∫ x in (0 : ℝ)..t, d x) = u t - v t := by
    have hh : ∀ x ∈ Ioo 0 t, HasDerivAt (u - v) (d x) x := by
      intro x hx
      have hxb : x ∈ Ioo 0 b := ⟨hx.1, hx.2.trans_le ht'⟩
      exact (du x hxb).sub (dv x hxb)
    simpa only [Pi.sub_apply, he, sub_self, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((hu.sub hv).mono sub) hh (cd.mono sub').intervalIntegrable
  let m := ‖u t - v t‖
  have hm : 0 ≤ m := norm_nonneg _
  have bound : ∀ x ∈ Icc 0 t, ‖d x‖ ≤ L * m + L * g x := by
    intro x hx
    have hx' := sub hx
    have hu' : ‖u x - v x‖ ≤ m := hmax (Icc_subset_Icc_right ht.2 hx)
    unfold d
    rw [← sub_sub]
    refine (norm_sub_le _ _).trans (add_le_add
      ((hLip x hx').trans (mul_le_mul_of_nonneg_left hu' hl.le)) ?_)
    rw [norm_smul, Real.norm_of_nonneg (hn x hx'), mul_comm L]
    exact mul_le_mul_of_nonneg_left (hBd x hx') (hn x hx')
  have gt := (hg.mono sub').intervalIntegrable (μ := volume)
  have heq : m ≤ t * (L * m) + L * Layer.cumulative g t := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le (f := d) ht.1
      (.of_forall fun x hx => bound x (Ioc_subset_Icc_self hx))
      ((intervalIntegrable_const (c := L * m)).add (gt.const_mul L))
    rw [integ, intervalIntegral.integral_add intervalIntegrable_const (gt.const_mul L),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
      smul_eq_mul] at hi
    exact hi
  have subz : uIcc 0 z ⊆ uIcc 0 b := by
    rw [uIcc_of_le hz.1, uIcc_of_le hb.le]
    exact Icc_subset_Icc_right hz.2
  have hg' : ContinuousOn g (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
  have hsum : Layer.cumulative g t ≤ Layer.cumulative g z := by
    apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 _
      (hg'.mono subz).intervalIntegrable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact hn x ⟨hx.1.le, hx.2.trans hz.2⟩
  have small : 2 * L * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2 * L)).trans hs
  have atz : ‖u z - v z‖ ≤ m := hmax (right_mem_Icc.mpr hz.1)
  linarith only [atz, heq, mul_le_mul_of_nonneg_left hsum hl.le,
    mul_le_mul_of_nonneg_right small hm]

end StellarReconstruction.LayerState
