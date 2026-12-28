import StellarReconstruction.Growing
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A global positive solution of the string equation, for the reduction of
order. We iterate a two-component Volterra equation on the half-line. Each
term is bounded by a geometric sequence in an exponential weight on any
compact interval. Neither q nor its inverse needs a global bound. -/

noncomputable section
namespace StellarReconstruction.Volterra

open MeasureTheory Set Filter Topology

/-- False selects the amplitude U, true its derivative V. -/
def weight (q : ℝ → ℝ) (b : Bool) (x : ℝ) : ℝ := if b then q x else 1

def term (q : ℝ → ℝ) : ℕ → Bool → ℝ → ℝ
  | 0 => fun _ _ => 1
  | n + 1 => fun b x => ∫ t in (0 : ℝ)..x, weight q b t * term q n (!b) t

def series (q : ℝ → ℝ) (b : Bool) (x : ℝ) : ℝ := ∑' n, term q n b x

variable {q : ℝ → ℝ} {M R : ℝ}

theorem weight_cont (hc : ContinuousOn q (Ici 0)) (b : Bool) :
    ContinuousOn (weight q b) (Ici 0) := by
  cases b
  · exact continuousOn_const
  · exact hc

theorem weight_pos (hp : ∀ x, 0 ≤ x → 0 < q x) (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    0 < weight q b x := by
  cases b
  · exact zero_lt_one
  · exact hp x hx

theorem term_cont (hc : ContinuousOn q (Ici 0)) (hR : 0 ≤ R) (n : ℕ) (b : Bool) :
    ContinuousOn (term q n b) (Icc 0 R) := by
  induction n generalizing b with
  | zero => exact continuousOn_const
  | succ n ih =>
    rw [term]
    have h := ((weight_cont hc b).mono Icc_subset_Ici_self).fun_mul (ih (!b))
    rw [← uIcc_of_le hR] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval' h.intervalIntegrable left_mem_uIcc

theorem term_nonneg (hp : ∀ x, 0 ≤ x → 0 < q x) (n : ℕ) (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ term q n b x := by
  induction n generalizing b x with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [term]
    exact intervalIntegral.integral_nonneg hx fun _ ht =>
      mul_nonneg (weight_pos hp _ ht.1).le (ih _ ht.1)

/-- Integration against the uniform coefficient bound gains a factor of 1/2. -/
theorem integrate_bound (n : ℕ) (M x : ℝ) :
    (∫ t in (0 : ℝ)..x, M * ((1 / 2 : ℝ) ^ n * Real.exp (2 * M * t))) ≤
      (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * M * x) := by
  let F : ℝ → ℝ := fun t => (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * M * t)
  have he : (∫ t in (0 : ℝ)..x, M * ((1 / 2 : ℝ) ^ n * Real.exp (2 * M * t))) =
      F x - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    · intro t _
      unfold F
      convert (((hasDerivAt_id' t).const_mul (2 * M)).exp.const_mul
        ((1 / 2 : ℝ) ^ (n + 1))) using 1
      rw [pow_succ]
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [he]
  exact sub_le_self _ (by unfold F; positivity)

theorem term_bound (hc : ContinuousOn q (Ici 0)) (hp : ∀ x, 0 ≤ x → 0 < q x)
    (hM : 1 ≤ M) (hq : ∀ x ∈ Icc 0 R, q x ≤ M) (n : ℕ) (b : Bool)
    {x : ℝ} (hx : x ∈ Icc 0 R) :
    term q n b x ≤ (1 / 2 : ℝ) ^ n * Real.exp (2 * M * x) := by
  have hm := zero_le_one.trans hM
  induction n generalizing b x with
  | zero =>
    rw [term, pow_zero, one_mul, Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) hx.1
  | succ n ih =>
    rw [term]
    refine le_trans ?_ (integrate_bound n M x)
    have h := ((weight_cont hc b).mono Icc_subset_Ici_self).fun_mul (term_cont hc hx.1 n (!b))
    rw [← uIcc_of_le hx.1] at h
    refine intervalIntegral.integral_mono_on hx.1 h.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    have ht' : t ∈ Icc 0 R := ⟨ht.1, ht.2.trans hx.2⟩
    have le : weight q b t ≤ M := by
      cases b
      · exact hM
      · exact hq _ ht'
    exact mul_le_mul le (ih (!b) ht') (term_nonneg hp _ _ ht.1) hm

/-- One compact-interval majorant for the series and both integrands. -/
theorem majorant (hc : ContinuousOn q (Ici 0)) (hp : ∀ x, 0 ≤ x → 0 < q x) (R : ℝ) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ n b x, x ∈ Icc 0 R →
      ‖term q n b x‖ ≤ B n ∧ ‖weight q b x * term q n (!b) x‖ ≤ B n := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (hc.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self))
  let M := max 1 K
  have hM : 1 ≤ M := le_max_left _ _
  have hm := zero_le_one.trans hM
  have hq : ∀ x ∈ Icc 0 R, q x ≤ M :=
    fun x hx => (hK (mem_image_of_mem q hx)).trans (le_max_right _ _)
  let A := fun n : ℕ => (1 / 2 : ℝ) ^ n * Real.exp (2 * M * R)
  have summ : Summable A :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_right _
  refine ⟨_, summ.mul_left M, ?_⟩
  intro n b x hx
  have ht (d : Bool) : term q n d x ≤ A n := by
    refine (term_bound hc hp hM hq n d hx).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx.2 (by positivity))) (by positivity)
  have hw : weight q b x ≤ M := by
    cases b
    · exact hM
    · exact hq _ hx
  rw [Real.norm_of_nonneg (term_nonneg hp _ _ hx.1),
    Real.norm_of_nonneg (mul_nonneg (weight_pos hp _ hx.1).le (term_nonneg hp _ _ hx.1))]
  exact ⟨(ht b).trans (le_mul_of_one_le_left (by unfold A; positivity) hM),
    mul_le_mul hw (ht (!b)) (term_nonneg hp _ _ hx.1) hm⟩

theorem series_summable (hc : ContinuousOn q (Ici 0)) (hp : ∀ x, 0 ≤ x → 0 < q x)
    (b : Bool) {x : ℝ} (hx : 0 ≤ x) : Summable (fun n => term q n b x) := by
  obtain ⟨_, hs, hm⟩ := majorant hc hp x
  exact Summable.of_norm_bounded hs fun n => (hm n b x (right_mem_Icc.mpr hx)).1

theorem series_cont (hc : ContinuousOn q (Ici 0)) (hp : ∀ x, 0 ≤ x → 0 < q x)
    (b : Bool) : ContinuousOn (series q b) (Ici 0) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  obtain ⟨R, hxR⟩ := exists_gt x
  have hR : 0 ≤ R := le_trans hx hxR.le
  obtain ⟨_, hs, hm⟩ := majorant hc hp R
  refine ⟨Iio R, isOpen_Iio, hxR, ?_⟩
  have h : ContinuousOn (series q b) (Icc 0 R) :=
    continuousOn_tsum (fun n => term_cont hc hR n b) hs (fun n t ht => (hm n b t ht).1)
  exact h.mono (fun _ ht => ⟨ht.1, le_of_lt ht.2⟩)

/-- The convergent Picard series solves the Volterra integral equation. -/
theorem series_eq (hc : ContinuousOn q (Ici 0)) (hp : ∀ x, 0 ≤ x → 0 < q x)
    (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    series q b x = 1 + ∫ t in (0 : ℝ)..x, weight q b t * series q (!b) t := by
  obtain ⟨B, hs, hm⟩ := majorant hc hp x
  have sub : uIoc 0 x ⊆ Icc 0 x := by rw [uIoc_of_le hx]; exact Ioc_subset_Icc_self
  have h : HasSum (fun n => term q (n + 1) b x)
      (∫ t in (0 : ℝ)..x, weight q b t * series q (!b) t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n t => weight q b t * term q n (!b) t) (fun n _ => B n)
      (fun n => ?_) (fun n => .of_forall fun t ht => (hm n b t (sub ht)).2)
      (.of_forall fun _ _ => hs) intervalIntegrable_const
      (.of_forall fun t ht => ((series_summable hc hp (!b) (sub ht).1).hasSum).mul_left _)
    have c := ((weight_cont hc b).mono Icc_subset_Ici_self).fun_mul (term_cont hc hx n (!b))
    exact (c.mono sub).aestronglyMeasurable measurableSet_uIoc
  unfold series
  rw [(series_summable hc hp b hx).tsum_eq_zero_add, h.tsum_eq]
  rfl

theorem series_deriv (hc : ContinuousOn q (Ici 0)) (hp : ∀ x, 0 ≤ x → 0 < q x)
    (b : Bool) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (series q b) (weight q b x * series q (!b) x) x := by
  have h := (weight_cont hc b).fun_mul (series_cont hc hp (!b))
  have sub : uIcc 0 x ⊆ Ici 0 := by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self
  have hd := intervalIntegral.integral_hasDerivAt_right (h.mono sub).intervalIntegrable
    ((h.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (h.continuousAt (Ici_mem_nhds hx))
  apply (hd.const_add 1).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with t ht
  exact series_eq hc hp b ht

theorem exists_growing (hc : ContinuousOn q (Ici 0)) (hp : ∀ x, 0 ≤ x → 0 < q x) :
    ∃ U V, Growing.Solution q U V := by
  refine ⟨series q false, series q true, series_cont hc hp false, series_cont hc hp true,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [weight, Bool.false_eq_true, ite_false, one_mul, Bool.not_false]
      using series_deriv hc hp false hx
  · exact fun _ hx => series_deriv hc hp true hx
  · intro x hx
    have h := (series_summable hc hp false hx).sum_le_tsum {0, 1}
      (fun n _ => term_nonneg hp n false hx)
    simpa [term, weight, intervalIntegral.integral_const, series] using h
  · intro x hx
    exact (series_summable hc hp true hx).le_tsum 0 fun n _ => term_nonneg hp n true hx

end StellarReconstruction.Volterra
