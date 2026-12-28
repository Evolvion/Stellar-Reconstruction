import StellarReconstruction.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Sections II and V. Passage from the smooth phases to a common depth
system. A finite set of equilibrium density jumps can alter the derivatives
of h and v individually. Their sum has a continuous rate and extends across
every such interface. -/

noncomputable section
namespace StellarReconstruction.BackgroundFlow

open Set Filter Topology Reconstruction Depth Inverse

/-- If the rate in all smooth phases extends continuously, it gives the
actual derivative at each interface. The starting sphere is in vacuum,
where the derivative is already known on both sides. -/
theorem through_interfaces {u w : ℝ → ℝ} {S : Set ℝ}
    (hs : S.Finite) (h0 : 0 ∉ S) (hu : ContinuousOn u (Ici 0))
    (hw : ContinuousOn w (Ici 0)) (der : ∀ t, 0 ≤ t → t ∉ S → HasDerivAt u (w t) t)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (w t) t := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    exact der 0 le_rfl h0
  let s := Ici 0 \ S
  have smem : s ∈ 𝓝[≠] t := by
    have away : (S \ {t})ᶜ ∈ 𝓝 t := hs.sdiff.isClosed.compl_mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds away,
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hp)] with y hy hn hpos
    exact ⟨hpos, fun h => hn ⟨h, hy⟩⟩
  have diff : DifferentiableOn ℝ u s := fun y hy =>
    (der y hy.1 hy.2).differentiableAt.differentiableWithinAt
  have hlim : Tendsto (deriv u) (𝓝[≠] t) (𝓝 (w t)) := by
    refine ((hw.continuousAt (Ici_mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [smem] with y hy
    exact (der y hy.1 hy.2).deriv.symm
  have cont : ContinuousWithinAt u s t := (hu.continuousWithinAt ht).mono sdiff_subset
  have hl := hasDerivWithinAt_Iic_of_tendsto_deriv diff cont
    (nhdsLT_le_nhdsNE t smem) (hlim.mono_left (nhdsLT_le_nhdsNE t))
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv diff cont
    (nhdsGT_le_nhdsNE t smem) (hlim.mono_left (nhdsGT_le_nhdsNE t))
  simpa using hl.union hr

/-- E is the scaled density 4πr²ε. Its values on S are immaterial.
The algebraic constraints are imposed at each finite depth, including S. -/
structure Phases (a : ℝ) (x : Profile) (E : ℝ → ℝ) (S : Set ℝ) : Prop where
  interfaces : S.Finite
  exterior : 0 ∉ S
  ads : 0 ≤ a
  radius : ∀ t, 0 ≤ t → 0 < x.r t
  lapse : ∀ t, 0 ≤ t → 0 < x.N t
  metric : ∀ t, 0 ≤ t → 0 < x.h t
  mass : ∀ t, 0 ≤ t → 0 ≤ x.m t
  pressure : ∀ t, 0 ≤ t → 0 ≤ x.p t
  cr : ContinuousOn x.r (Ici 0)
  cN : ContinuousOn x.N (Ici 0)
  cm : ContinuousOn x.m (Ici 0)
  cp : ContinuousOn x.p (Ici 0)
  radial : ∀ t, 0 ≤ t → x.h t ^ 2 = 1 - 2 * (x.m t / x.r t) + a * x.r t ^ 2
  hydro : ∀ t, 0 ≤ t → x.h t * x.v t =
    x.m t / x.r t + 4 * Real.pi * x.r t ^ 2 * x.p t + a * x.r t ^ 2
  dr : ∀ t, 0 ≤ t → t ∉ S → HasDerivAt x.r (-(x.r t) * x.h t) t
  dN : ∀ t, 0 ≤ t → t ∉ S → HasDerivAt x.N (-(x.v t) * x.N t) t
  dh : ∀ t, 0 ≤ t → t ∉ S → HasDerivAt x.h
    (E t + 4 * Real.pi * x.r t ^ 2 * x.p t - x.h t * x.v t) t
  dv : ∀ t, 0 ≤ t → t ∉ S → HasDerivAt x.v
    ((x.h t + x.v t) * x.v t - E t - 3 * (4 * Real.pi * x.r t ^ 2 * x.p t)
      - 3 * (a * x.r t ^ 2)) t

variable {a M R : ℝ} {x : Profile} {E : ℝ → ℝ} {S : Set ℝ}

theorem metric_cont (h : Phases a x E S) : ContinuousOn x.h (Ici 0) := by
  have c : ContinuousOn (fun t => 1 - 2 * (x.m t / x.r t) + a * x.r t ^ 2) (Ici 0) :=
    (continuousOn_const.sub (continuousOn_const.mul
      (h.cm.div h.cr (fun t ht => (h.radius t ht).ne')))).add
        (continuousOn_const.mul (h.cr.pow 2))
  refine c.sqrt.congr ?_
  intro t ht
  simp only [← h.radial t ht, Real.sqrt_sq (h.metric t ht).le]

theorem slope_cont (h : Phases a x E S) : ContinuousOn x.v (Ici 0) := by
  have c : ContinuousOn
      (fun t => x.m t / x.r t + 4 * Real.pi * x.r t ^ 2 * x.p t + a * x.r t ^ 2) (Ici 0) :=
    ((h.cm.div h.cr (fun t ht => (h.radius t ht).ne')).add
      ((continuousOn_const.mul (h.cr.pow 2)).mul h.cp)).add (continuousOn_const.mul (h.cr.pow 2))
  refine (c.div (metric_cont h) fun t ht => (h.metric t ht).ne').congr ?_
  intro t ht
  exact (eq_div_iff (h.metric t ht).ne').mpr ((mul_comm _ _).trans (h.hydro t ht))

theorem slope_nonneg (h : Phases a x E S) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x.v t := by
  apply nonneg_of_mul_nonneg_right _ (h.metric t ht)
  rw [h.hydro t ht]
  have hm := h.mass t ht
  have hr := h.radius t ht
  have ha := h.ads
  have hp := h.pressure t ht
  positivity

/-- Inward equation (7) for A, now across the full half-line. -/
theorem sum_rate (h : Phases a x E S) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (A x) (1 - A x t ^ 2 + 2 * x.v t ^ 2) t := by
  have ca : ContinuousOn (A x) (Ici 0) := (metric_cont h).fun_add (slope_cont h)
  refine through_interfaces (w := fun s => 1 - A x s ^ 2 + 2 * x.v s ^ 2)
    h.interfaces h.exterior ca ?_ ?_ t ht
  · exact (continuousOn_const.sub (ca.pow 2)).add
      (continuousOn_const.mul ((slope_cont h).pow 2))
  · intro s hs hi
    exact Geometry.inward_gradient (h.radial s hs) (h.hydro s hs) (h.dh s hs hi) (h.dv s hs hi)

theorem background (h : Phases a x E S) : Background a (source x) x := by
  refine ⟨h.radius, h.lapse, h.metric, slope_nonneg h, metric_cont h, ?_, ?_,
    sum_rate h, fun _ _ => rfl, h.radial, h.hydro⟩
  · exact through_interfaces h.interfaces h.exterior h.cr
      (h.cr.neg.fun_mul (metric_cont h)) h.dr
  · exact through_interfaces h.interfaces h.exterior h.cN
      ((slope_cont h).neg.fun_mul h.cN) h.dN

/-- For the central asymptotic we only need the mean value theorem on a
tail. No differentiation of asymptotic equivalences is involved. -/
theorem asymptotic_slope {H D : ℝ → ℝ} {c : ℝ}
    (hd : ∀ z, 0 < z → HasDerivAt H (D z) z) (hl : Tendsto D atTop (𝓝 c)) :
    Tendsto (fun z => H z / z) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds] at hl ⊢
  intro ε hε
  have hp := half_pos hε
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((hl _ hp).and (eventually_gt_atTop 0))
  have hap := (ha a le_rfl).2
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop (|H a - c * a| / (ε / 2))]
    with z hz hlarge
  have hzp := hap.trans hz
  have hc : ContinuousOn H (Icc a z) := fun y hy =>
    (hd y (hap.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope H D hz hc
    (fun t ht => hd t (hap.trans ht.1))
  have hm := (ha y hy.1.le).1
  rw [Real.dist_eq, abs_lt] at hm
  rw [eq_div_iff (sub_pos.mpr hz).ne'] at he
  rw [div_lt_iff₀ hp, abs_lt] at hlarge
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hzp, div_lt_iff₀ hzp]
  constructor <;> nlinarith only [he, hlarge.1, hlarge.2,
    mul_lt_mul_of_pos_right hm.1 (sub_pos.mpr hz), mul_lt_mul_of_pos_right hm.2 (sub_pos.mpr hz),
    mul_pos hp hap]

/-- Relation (25) from the string coordinate to the inward depth.
The asymptotic data are the central lapse, the flat radial metric limit
and the leading coefficient of v in areal radius. -/
structure Coordinate (x : Profile) (τ : ℝ → ℝ) (N₀ γ : ℝ) : Prop where
  start : τ 0 = 0
  cont : ContinuousOn τ (Ici 0)
  nonneg : ∀ z, 0 ≤ z → 0 ≤ τ z
  rate : ∀ z, 0 < z → HasDerivAt τ (source x (τ z)) z
  lapse : 0 < N₀
  coefficient : 0 < γ
  lapse_limit : Tendsto (fun z => x.N (τ z)) atTop (𝓝 N₀)
  metric_limit : Tendsto (fun z => x.h (τ z)) atTop (𝓝 1)
  slope_limit : Tendsto (fun z => x.v (τ z) / x.r (τ z) ^ 2) atTop (𝓝 γ)

variable {τ : ℝ → ℝ} {N₀ γ : ℝ}

/-- The density in (20) as a function of the inward string coordinate. -/
def density (x : Profile) (τ : ℝ → ℝ) (z : ℝ) :=
  x.v (τ z) ^ 4 / (x.r (τ z) * x.N (τ z)) ^ 2

theorem inverse_cube (h : Phases a x E S) (c : Coordinate x τ N₀ γ) :
    Tendsto (fun z => (x.r (τ z) ^ 3)⁻¹ / z) atTop (𝓝 (3 * γ ^ 2 / N₀)) := by
  let D := fun z => 3 * x.h (τ z) * (x.v (τ z) / x.r (τ z) ^ 2) ^ 2 / x.N (τ z)
  have lim : Tendsto D atTop (𝓝 (3 * γ ^ 2 / N₀)) := by
    have H := ((c.metric_limit.const_mul 3).mul (c.slope_limit.pow 2)).div c.lapse_limit c.lapse.ne'
    rw [mul_one] at H
    exact H
  refine asymptotic_slope (H := fun z => (x.r (τ z) ^ 3)⁻¹) ?_ lim
  intro z hz
  have t := c.nonneg z hz.le
  have hr := h.radius _ t
  have hN := h.lapse _ t
  have dr := ((background h).dr _ t).comp z (c.rate z hz)
  have dn : (x.r ∘ τ) z ^ 3 ≠ 0 := (pow_pos hr 3).ne'
  apply ((dr.fun_pow 3).inv dn).congr_deriv
  unfold D source
  simp only [Function.comp_apply]
  norm_num
  field_simp

/-- The factor 1/9 in (22) follows by cancellation of both central constants. -/
theorem density_limit (h : Phases a x E S) (c : Coordinate x τ N₀ γ) :
    Tendsto (fun z => z ^ 2 * density x τ z) atTop (𝓝 (1 / 9)) := by
  have hn := c.lapse
  have hg := c.coefficient
  have ht := (((c.slope_limit.pow 2).div c.lapse_limit hn.ne').div (inverse_cube h c)
    (by positivity)).pow 2
  have he : (γ ^ 2 / N₀ / (3 * γ ^ 2 / N₀)) ^ 2 = 1 / 9 := by
    field_simp
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hr := h.radius _ (c.nonneg z hz.le)
  have hN := h.lapse _ (c.nonneg z hz.le)
  simp only [Pi.div_apply, density]
  field_simp

theorem slope_pos (h : Phases a x E S) (t : ℝ) (ht : 0 ≤ t)
    (active : 0 < x.m t ∨ 0 < x.p t) : 0 < x.v t := by
  apply pos_of_mul_pos_right _ (h.metric _ ht).le
  rw [h.hydro t ht]
  have hr := h.radius t ht
  have ha := h.ads
  rcases active with hm | hp
  · have hp := h.pressure t ht
    positivity
  · have hm := h.mass t ht
    positivity

theorem density_cont (h : Phases a x E S) (c : Coordinate x τ N₀ γ) :
    ContinuousOn (density x τ) (Ici 0) := by
  have sub : MapsTo τ (Ici 0) (Ici 0) := fun z hz => c.nonneg z hz
  have cv := (slope_cont h).comp c.cont sub
  have cr := h.cr.comp c.cont sub
  have cn := h.cN.comp c.cont sub
  exact (cv.pow 4).div ((cr.mul cn).pow 2) fun z hz =>
    (pow_pos (mul_pos (h.radius _ (sub hz)) (h.lapse _ (sub hz))) 2).ne'

/-- The input coordinate agrees with the depth obtained by integrating the
recovered string, even when the interval contains several interfaces. -/
theorem coordinate_eq (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (z : ℝ) (hz : 0 ≤ z) : depth (density x τ) z = τ z := by
  have sub : uIcc 0 z ⊆ Ici 0 := by
    rw [uIcc_of_le hz]
    exact Icc_subset_Ici_self
  have d : ∀ u ∈ Ioo 0 z, HasDerivAt τ (Real.sqrt (density x τ u)) u := by
    intro u hu
    have t := c.nonneg u hu.1.le
    exact (c.rate u hu.1).congr_deriv
      (Geometry.string_forcing (mul_pos (h.radius _ t) (h.lapse _ t))).symm
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz
    (c.cont.mono Icc_subset_Ici_self) d ((density_cont h c).sqrt.mono sub).intervalIntegrable
  rw [c.start, sub_zero] at hi
  exact hi

/-- All reduced stellar hypotheses for the inverse theorem, from the
phase equations and the three regular-center limits. Positive pressure
suffices wherever the enclosed mass vanishes. -/
theorem candidate (h : Phases a x E S) (c : Coordinate x τ N₀ γ)
    (active : ∀ t, 0 ≤ t → 0 < x.m t ∨ 0 < x.p t) (ex : Exterior x M R) :
    Candidate a M R (density x τ) x := by
  refine ⟨⟨density_cont h c, ?_, density_limit h c⟩, background h, ex, ?_⟩
  · intro z hz
    have t := c.nonneg z hz
    exact div_pos (pow_pos (slope_pos h _ t (active _ t)) 4)
      (pow_pos (mul_pos (h.radius _ t) (h.lapse _ t)) 2)
  · intro z hz
    rw [coordinate_eq h c z hz]
    have t := c.nonneg z hz
    exact Geometry.string_forcing (mul_pos (h.radius _ t) (h.lapse _ t))

end StellarReconstruction.BackgroundFlow
