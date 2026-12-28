import StellarReconstruction.Reconstruction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Section V. From agreement at equal depth to agreement in physical
radius. The mass derivative law and its exceptional null sets are given in
areal radius. This avoids any assumption about preservation of null sets
under the depth change near the center. -/

noncomputable section
namespace StellarReconstruction.Areal

open MeasureTheory Set Filter Topology Reconstruction

variable {a R : ℝ} {b : ℝ → ℝ} {x y : Profile}

theorem radius_decreasing (hx : Background a b x) : StrictAntiOn x.r (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t => -(x.r t) * x.h t)
    (convex_Ici 0) (fun t ht => (hx.dr t ht).continuousAt.continuousWithinAt) ?_ ?_
  · intro t ht
    exact (hx.dr t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hn : 0 ≤ t := interior_subset ht
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hx.radius t hn)) (hx.metric t hn)

/-- Every positive radius through the reference sphere corresponds to exactly
one finite depth. The center is obtained only by a limit. -/
theorem radius_bijective (hx : Background a b x) (hc : Tendsto x.r atTop (𝓝 0)) :
    BijOn x.r (Ici 0) (Ioc 0 (x.r 0)) := by
  have hd := radius_decreasing hx
  refine ⟨fun t ht => ⟨hx.radius t ht, hd.antitoneOn (mem_Ici.mpr le_rfl) ht ht⟩,
    hd.injOn, ?_⟩
  intro r hr
  obtain ⟨T, hT, htr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hc.eventually (gt_mem_nhds hr.1))).exists
  have c : ContinuousOn x.r (Icc 0 T) :=
    fun t ht => (hx.dr t ht.1).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hT c
    (show r ∈ Icc (x.r T) (x.r 0) from ⟨le_of_lt htr, hr.2⟩)
  exact ⟨t, ht.1, he⟩

/-- A continuous areal field F and its value u in the depth coordinate. -/
structure Field (x : Profile) (R : ℝ) (u F : ℝ → ℝ) : Prop where
  cont : ContinuousOn F (Icc 0 R)
  pull : ∀ t, 0 ≤ t → F (x.r t) = u t

theorem field_unique {u v F G : ℝ → ℝ} (hx : Background a b x)
    (hc : Tendsto x.r atTop (𝓝 0)) (hr : x.r 0 = R)
    (h : SameProfile x y) (he : EqOn u v (Ici 0))
    (hf : Field x R u F) (hg : Field y R v G) : EqOn F G (Icc 0 R) := by
  subst R
  have hpos : EqOn F G (Ioc 0 (x.r 0)) := by
    intro r hrad
    obtain ⟨t, ht, rfl⟩ := (radius_bijective hx hc).surjOn hrad
    rw [hf.pull t ht, he ht, h.radius ht, hg.pull t ht]
  exact hpos.of_subset_closure hf.cont hg.cont Ioc_subset_Icc_self
    (closure_Ioc (hx.radius 0 le_rfl).ne).symm.subset

/-- Equation (28), allowing any null exceptional set, including phase jumps. -/
def MassLaw (R : ℝ) (m ε : ℝ → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasDerivAt m (4 * Real.pi * r ^ 2 * ε r) r

theorem density_ae {m n ε δ : ℝ → ℝ} (hm : EqOn m n (Icc 0 R))
    (hu : MassLaw R m ε) (hv : MassLaw R n δ) : ε =ᵐ[volume.restrict (Icc 0 R)] δ := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [hu, hv, ae_restrict_mem measurableSet_Ioo] with r h₁ h₂ hr
  have same : n =ᶠ[𝓝 r] m :=
    eventually_of_mem (Icc_mem_nhds hr.1 hr.2) fun _ h => (hm h).symm
  have he := (h₁.congr_of_eventuallyEq same).unique h₂
  have hp := hr.1
  exact mul_left_cancel₀ (by positivity : 4 * Real.pi * r ^ 2 ≠ 0) he

theorem common_point {ε δ : ℝ → ℝ} (h : ε =ᵐ[volume.restrict (Icc 0 R)] δ)
    {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ R) (hlt : l < u) :
    ∃ r ∈ Ioo l u, ε r = δ r := by
  have sub : Ioo l u ⊆ Icc 0 R := fun _ hr => ⟨hl.trans hr.1.le, hr.2.le.trans hu⟩
  have : (ae (volume.restrict (Ioo l u))).NeBot := ae_neBot.mpr
    (mt Measure.restrict_eq_zero.mp ((Measure.measure_Ioo_pos volume).mpr hlt).ne')
  exact ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset sub h)).exists

/-- Interior trace, including the inner side of the outer reference sphere. -/
theorem left_trace {ε δ : ℝ → ℝ} (h : ε =ᵐ[volume.restrict (Icc 0 R)] δ)
    {z u v : ℝ} (hz : z ∈ Ioc 0 R)
    (hu : Tendsto ε (𝓝[<] z) (𝓝 u)) (hv : Tendsto δ (𝓝[<] z) (𝓝 v)) : u = v := by
  apply tendsto_nhds_unique_of_frequently_eq hu hv
  intro hn
  obtain ⟨l, hl, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  obtain ⟨r, hr, he⟩ := common_point h (le_max_left 0 l) hz.2 (max_lt hz.1 hl)
  exact hs ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩ he

/-- Exterior trace at an interface, or the central density limit at zero. -/
theorem right_trace {ε δ : ℝ → ℝ} (h : ε =ᵐ[volume.restrict (Icc 0 R)] δ)
    {z u v : ℝ} (hz : z ∈ Ico 0 R)
    (hu : Tendsto ε (𝓝[>] z) (𝓝 u)) (hv : Tendsto δ (𝓝[>] z) (𝓝 v)) : u = v := by
  apply tendsto_nhds_unique_of_frequently_eq hu hv
  intro hn
  obtain ⟨l, hl, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨r, hr, he⟩ := common_point h hz.1 (min_le_left R l) (lt_min hz.2 hl)
  exact hs ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ he

/-- Each candidate may have its own set of interfaces. -/
theorem mass_law_off_interfaces {m ε : ℝ → ℝ} {S : Set ℝ} (hs : S.Finite)
    (hd : ∀ r ∈ Ioo 0 R, r ∉ S → HasDerivAt m (4 * Real.pi * r ^ 2 * ε r) r) :
    MassLaw R m ε := by
  have hn : ∀ᵐ r ∂volume, r ∉ S := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hs.measure_zero volume
  unfold MassLaw
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hn] with r hr h
  exact hd r hr h

structure Fields where
  N : ℝ → ℝ
  h : ℝ → ℝ
  v : ℝ → ℝ
  m : ℝ → ℝ
  p : ℝ → ℝ
  ε : ℝ → ℝ

/-- R is the radius of the starting sphere, which can lie outside the star. -/
structure Represents (x : Profile) (R : ℝ) (X : Fields) : Prop where
  lapse : Field x R x.N X.N
  metric : Field x R x.h X.h
  slope : Field x R x.v X.v
  mass : Field x R x.m X.m
  pressure : Field x R x.p X.p
  density : MassLaw R X.m X.ε

structure Agreement (R : ℝ) (X Y : Fields) : Prop where
  lapse : EqOn X.N Y.N (Icc 0 R)
  metric : EqOn X.h Y.h (Icc 0 R)
  slope : EqOn X.v Y.v (Icc 0 R)
  mass : EqOn X.m Y.m (Icc 0 R)
  pressure : EqOn X.p Y.p (Icc 0 R)
  density : X.ε =ᵐ[volume.restrict (Icc 0 R)] Y.ε
  inner : ∀ {z u v : ℝ}, z ∈ Ioc 0 R →
    Tendsto X.ε (𝓝[<] z) (𝓝 u) → Tendsto Y.ε (𝓝[<] z) (𝓝 v) → u = v
  outer : ∀ {z u v : ℝ}, z ∈ Ico 0 R →
    Tendsto X.ε (𝓝[>] z) (𝓝 u) → Tendsto Y.ε (𝓝[>] z) (𝓝 v) → u = v

/-- Theorem 1 in areal radius, including the center by continuity. The
density is fixed up to null sets, with equal one-sided traces wherever
these exist. Only one radius needs to be shown to tend to zero. -/
theorem fields_unique {X Y : Fields} (hx : Background a b x) (h : SameProfile x y)
    (hc : Tendsto x.r atTop (𝓝 0)) (hr : x.r 0 = R)
    (hu : Represents x R X) (hv : Represents y R Y) : Agreement R X Y := by
  have hm := field_unique hx hc hr h h.mass hu.mass hv.mass
  have hd := density_ae hm hu.density hv.density
  exact ⟨field_unique hx hc hr h h.lapse hu.lapse hv.lapse,
    field_unique hx hc hr h h.metric hu.metric hv.metric,
    field_unique hx hc hr h h.slope hu.slope hv.slope, hm,
    field_unique hx hc hr h h.pressure hu.pressure hv.pressure,
    hd, fun hz => left_trace hd hz, fun hz => right_trace hd hz⟩

end StellarReconstruction.Areal
