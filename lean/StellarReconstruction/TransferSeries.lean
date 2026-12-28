import StellarReconstruction.Volterra
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The two-component Volterra series with complex frequency. The
initial components are both one. Taking the even and odd parts in
frequency gives the two canonical transfer columns. -/

noncomputable section
namespace StellarReconstruction.TransferSeries

open Set Filter Topology Volterra Inverse

variable {f : ℝ → ℝ} {M L R x : ℝ}

theorem scaled_bound (h : Regular f) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hw : ∀ b t, t ∈ Icc 0 R → L * weight f b t ≤ M)
    (n : ℕ) (b : Bool) (hx : x ∈ Icc 0 R) :
    L ^ n * term f n b x ≤ (1 / 2 : ℝ) ^ n * Real.exp (2 * M * x) := by
  induction n generalizing b x with
  | zero =>
    simp only [term, pow_zero, one_mul, Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) hx.1
  | succ n ih =>
    rw [term, ← intervalIntegral.integral_const_mul]
    refine le_trans ?_ (integrate_bound n M x)
    have c := ((weight_cont h.cont b).mono Icc_subset_Ici_self).fun_mul
      (term_cont h.cont hx.1 n (!b))
    rw [← uIcc_of_le hx.1] at c
    refine intervalIntegral.integral_mono_on hx.1 (c.intervalIntegrable.const_mul _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    have mem : t ∈ Icc 0 R := ⟨ht.1, ht.2.trans hx.2⟩
    rw [pow_succ, mul_assoc, ← mul_assoc L, mul_left_comm]
    exact mul_le_mul (hw b t mem) (ih (!b) mem)
      (mul_nonneg (pow_nonneg hL n) (term_nonneg h.pos n (!b) ht.1)) hM

/-- Uniform on a product of an interval and a frequency disk. -/
theorem majorize (h : Regular f) (R : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ (n : ℕ) (b : Bool) (t : ℝ) (z : ℂ),
      t ∈ Icc 0 R → ‖z‖ ≤ L → ‖z ^ n * (term f n b t : ℂ)‖ ≤ B n := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (h.cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self))
  let M := L * max 1 K
  have hm : 0 ≤ M := by unfold M; positivity
  have hw : ∀ b t, t ∈ Icc 0 R → L * weight f b t ≤ M := by
    intro b t ht
    apply mul_le_mul_of_nonneg_left _ hL
    cases b
    · exact le_max_left _ _
    · exact (hK (mem_image_of_mem f ht)).trans (le_max_right _ _)
  refine ⟨_, (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_right (Real.exp (2 * M * R)), ?_⟩
  intro n b t z ht hz
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (term_nonneg h.pos n b ht.1)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz n)
    (term_nonneg h.pos n b ht.1)).trans ((scaled_bound h hL hm hw n b ht).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (by positivity)

def eval (f : ℝ → ℝ) (b : Bool) (z : ℂ) (t : ℝ) :=
  ∑' n : ℕ, z ^ n * (term f n b t : ℂ)

theorem summable (h : Regular f) (b : Bool) (z : ℂ) (hx : 0 ≤ x) :
    Summable (fun n : ℕ => z ^ n * (term f n b x : ℂ)) := by
  obtain ⟨_, hs, hb⟩ := majorize h x (norm_nonneg z)
  exact Summable.of_norm_bounded hs fun n => hb n b x z (right_mem_Icc.mpr hx) le_rfl

theorem entire (h : Regular f) (b : Bool) (hx : 0 ≤ x) :
    Differentiable ℂ (fun z => eval f b z x) := by
  intro z
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by simp
  obtain ⟨_, hs, hb⟩ := majorize h x (show 0 ≤ ‖z‖ + 1 by positivity)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n w => w ^ n * (term f n b x : ℂ)) hs
    (fun n => by fun_prop) Metric.isOpen_ball (fun n w hw =>
      hb n b x w (right_mem_Icc.mpr hx) (by simpa using (Metric.mem_ball.mp hw).le))).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)

theorem spectral_zero (h : Regular f) (b : Bool) (hx : 0 ≤ x) : eval f b 0 x = 1 := by
  rw [eval, (summable h b 0 hx).tsum_eq_zero_add]
  simp [term, zero_pow]

theorem spectral_deriv (h : Regular f) (hx : 0 ≤ x) :
    HasDerivAt (fun z => eval f false z x) (x : ℂ) 0 := by
  let G := fun z : ℂ => ∑' n : ℕ, z ^ n * (term f (n+1) false x : ℂ)
  have hc : ContinuousOn G (Metric.ball 0 1) := by
    obtain ⟨B, hs, hb⟩ := majorize h x (show (0:ℝ) ≤ 1 by norm_num)
    refine continuousOn_tsum (fun n => by fun_prop)
      (hs.comp_injective (i := fun n => n+1) Nat.succ_injective) ?_
    intro n z hz
    have le : ‖z‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hz).le
    rw [norm_mul, norm_pow]
    have hh := hb (n+1) false x 1 (right_mem_Icc.mpr hx) (by simp)
    rw [one_pow, one_mul] at hh
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) le)).trans hh
  have h0 : G 0 = (x : ℂ) := by
    unfold G
    rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, zero_mul])]
    simp [term, weight, intervalIntegral.integral_const]
  have ht := (hc.continuousAt (Metric.ball_mem_nhds 0 zero_lt_one)).tendsto
  rw [h0] at ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  unfold G
  rw [slope_def_field, spectral_zero h false hx, sub_zero, eq_div_iff hn, eval,
    (summable h false z hx).tsum_eq_zero_add, pow_zero, term, Complex.ofReal_one,
    one_mul, add_sub_cancel_left, ← tsum_mul_right]
  exact tsum_congr fun n => by rw [pow_succ, mul_right_comm]

theorem spatial_cont (h : Regular f) (b : Bool) (z : ℂ) :
    ContinuousOn (eval f b z) (Ici 0) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  obtain ⟨R, htR⟩ := exists_gt t
  have hR : 0 ≤ R := le_trans ht htR.le
  obtain ⟨B, hs, hb⟩ := majorize h R (norm_nonneg z)
  have hc : ContinuousOn (eval f b z) (Icc 0 R) :=
    continuousOn_tsum (fun n => continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (term_cont h.cont hR n b))) hs
      (fun n x hx => hb n b x z hx le_rfl)
  exact ⟨Iio R, isOpen_Iio, htR, hc.mono fun _ hy => ⟨hy.1, le_of_lt hy.2⟩⟩

theorem spatial_eq (h : Regular f) (b : Bool) (z : ℂ) (hx : 0 ≤ x) :
    eval f b z x = 1 + ∫ t in (0 : ℝ)..x, z * (weight f b t : ℂ) * eval f (!b) z t := by
  obtain ⟨B, hs, hb⟩ := majorize h x (norm_nonneg z)
  have c := (weight_cont h.cont b).mono
    (show Icc 0 x ⊆ Ici 0 from Icc_subset_Ici_self)
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image c
  have sub : uIoc 0 x ⊆ Icc 0 x := by rw [uIoc_of_le hx]; exact Ioc_subset_Icc_self
  let F := fun (n : ℕ) t => z * (weight f b t : ℂ) * (z ^ n * (term f n (!b) t : ℂ))
  have hs' := hs.mul_left (‖z‖ * K)
  have hd : HasSum (fun n => ∫ t in (0 : ℝ)..x, F n t)
      (∫ t in (0 : ℝ)..x, z * (weight f b t : ℂ) * eval f (!b) z t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := F) (fun n _ => ‖z‖ * K * B n)
      (fun n => ?_) (fun n => .of_forall fun t ht => ?_)
      (.of_forall fun _ _ => hs') intervalIntegrable_const
      (.of_forall fun t ht => ((summable h (!b) z (sub ht).1).hasSum).mul_left _)
    · have hcont : ContinuousOn (F n) (Icc 0 x) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn c)).mul
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (term_cont h.cont hx n (!b))))
      exact (hcont.mono sub).aestronglyMeasurable measurableSet_uIoc
    · unfold F
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (weight_pos h.pos b (sub ht).1).le]
      have hkt := hK (mem_image_of_mem (weight f b) (sub ht))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hkt (norm_nonneg _))
        (hb n (!b) t z (sub ht) le_rfl) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((weight_pos h.pos _ (sub ht).1).le.trans hkt))
  rw [eval, (summable h b z hx).tsum_eq_zero_add, pow_zero, term,
    Complex.ofReal_one, one_mul, ← hd.tsum_eq]
  congr 1
  apply tsum_congr
  intro n
  rw [term, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold F
  simp only [pow_succ, Complex.ofReal_mul]
  ring

theorem initial (h : Regular f) (b : Bool) (z : ℂ) : eval f b z 0 = 1 := by
  simp [spatial_eq h b z le_rfl]

theorem spatial_deriv (h : Regular f) (b : Bool) (z : ℂ) (hx : 0 < x) :
    HasDerivAt (eval f b z) (z * (weight f b x : ℂ) * eval f (!b) z x) x := by
  have hc : ContinuousOn (fun t => z * (weight f b t : ℂ) * eval f (!b) z t) (Ici 0) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (weight_cont h.cont b))).mul (spatial_cont h (!b) z)
  have sub : uIcc 0 x ⊆ Ici 0 := by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.mono sub).intervalIntegrable
    ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hc.continuousAt (Ici_mem_nhds hx))
  apply (hd.const_add 1).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with t ht
  exact spatial_eq h b z ht

end StellarReconstruction.TransferSeries
