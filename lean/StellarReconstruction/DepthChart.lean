import StellarReconstruction.Depth

/-! Section V. The domain of the depth coordinate, including the endpoint ξ = 0. -/

noncomputable section
namespace StellarReconstruction.DepthChart

open MeasureTheory Set Filter Topology Depth

variable {f g : ℝ → ℝ}

/-- The a.e. identification of continuous string densities extends to every finite point. -/
theorem eqOn_of_ae (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (he : f =ᵐ[volume.restrict (Ici 0)] g) : EqOn f g (Ici 0) :=
  Measure.eqOn_of_ae_eq he hf hg (by rw [interior_Ici, closure_Ioi])

/-- Construct the inverse of the actual integral in (24). Only the restriction
to nonnegative depth enters the reconstruction. -/
theorem exists_chart (hf : ContinuousOn f (Ici 0)) (hp : ∀ z, 0 ≤ z → 0 < f z)
    (hu : ∀ t : ℝ, ∃ z, 0 ≤ z ∧ t ≤ depth f z) : ∃ ξ, Chart f ξ := by
  have zero : depth f 0 = 0 := by simp [depth]
  have inc := depth_increasing hf hp
  have nn (x : Ici (0 : ℝ)) : 0 ≤ depth f x := by
    exact zero.symm.le.trans (inc.monotoneOn (mem_Ici.mpr le_rfl) x.property x.property)
  let D : Ici (0 : ℝ) → Ici (0 : ℝ) := fun x => ⟨depth f x, nn x⟩
  have mono : StrictMono D := fun x y h => inc x.property y.property h
  have surj : Function.Surjective D := by
    intro t
    obtain ⟨z, hz, ht⟩ := hu t
    have sub : uIcc 0 z ⊆ Ici 0 := by rw [uIcc_of_le hz]; exact Icc_subset_Ici_self
    have c : ContinuousOn (depth f) (Icc 0 z) := by
      rw [← uIcc_of_le hz]
      exact intervalIntegral.continuousOn_primitive_interval
        ((hf.sqrt.mono sub).integrableOn_Icc)
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hz c
      (show (t : ℝ) ∈ Icc (depth f 0) (depth f z) from ⟨zero.symm ▸ t.property, ht⟩)
    exact ⟨⟨x, hx.1⟩, Subtype.ext he⟩
  let e := StrictMono.orderIsoOfSurjective D mono surj
  let clamp : ℝ → Ici (0 : ℝ) := fun t => ⟨max t 0, le_max_right t 0⟩
  have clamp_cont : Continuous clamp := (continuous_id.max continuous_const).subtype_mk _
  refine ⟨fun t => e.symm (clamp t), ?_, fun _ _ => (e.symm _).property, ?_⟩
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp clamp_cont)).continuousOn
  · intro t ht
    exact (congrArg Subtype.val (e.apply_symm_apply (clamp t))).trans (max_eq_left ht)

/-- A positive inverse-square lower bound on the tail gives an unbounded
logarithmic contribution to the depth integral. -/
theorem depth_unbounded (hf : ContinuousOn f (Ici 0)) {c : ℝ} (hc : 0 < c)
    (tail : ∀ᶠ z in atTop, c ≤ z ^ 2 * f z) (t : ℝ) :
    ∃ z, 0 ≤ z ∧ t ≤ depth f z := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (tail.and (eventually_gt_atTop 0))
  have apos := (ha a le_rfl).2
  let k := Real.sqrt c
  have hk : 0 < k := Real.sqrt_pos.mpr hc
  have hlim := Real.tendsto_log_atTop.const_mul_atTop hk
  obtain ⟨z, haz, htz⟩ := ((eventually_ge_atTop a).and
    (hlim.eventually (eventually_ge_atTop (t - depth f a + k * Real.log a)))).exists
  refine ⟨z, apos.le.trans haz, ?_⟩
  have sub : uIcc a z ⊆ Ici 0 := by
    rw [uIcc_of_le haz]
    exact fun _ h => apos.le.trans h.1
  have left : uIcc 0 a ⊆ Ici 0 := by
    rw [uIcc_of_le apos.le]
    exact Icc_subset_Ici_self
  have pos : ∀ x ∈ uIcc a z, 0 < x := by
    rw [uIcc_of_le haz]
    exact fun _ h => apos.trans_le h.1
  have int : IntervalIntegrable (fun x => k / x) volume a z :=
    (continuousOn_const.div continuousOn_id (fun x hx => (pos x hx).ne')).intervalIntegrable
  have eq : (∫ x in a..z, k / x) = k * Real.log z - k * Real.log a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => k * Real.log x) _ int
    intro x hx
    simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log (pos x hx).ne').const_mul k
  have bound : (∫ x in a..z, k / x) ≤ ∫ x in a..z, Real.sqrt (f x) := by
    refine intervalIntegral.integral_mono_on haz int (hf.sqrt.mono sub).intervalIntegrable ?_
    intro x hx
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt hc.le, div_le_iff₀ (sq_pos_of_pos (apos.trans_le hx.1)), mul_comm]
    exact (ha x hx.1).1
  have add : depth f a + (∫ x in a..z, Real.sqrt (f x)) = depth f z :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.sqrt.mono left).intervalIntegrable (hf.sqrt.mono sub).intervalIntegrable
  linarith only [htz, eq, bound, add]

/-- The density asymptotic from (22) therefore suffices to construct the chart. -/
theorem center_chart (hf : ContinuousOn f (Ici 0)) (hp : ∀ z, 0 ≤ z → 0 < f z)
    (hc : Tendsto (fun z => z ^ 2 * f z) atTop (𝓝 (1 / 9))) : ∃ ξ, Chart f ξ :=
  exists_chart hf hp (depth_unbounded hf (show (0 : ℝ) < 1 / 18 by norm_num)
    (hc.eventually_const_le (by norm_num)))

end StellarReconstruction.DepthChart
