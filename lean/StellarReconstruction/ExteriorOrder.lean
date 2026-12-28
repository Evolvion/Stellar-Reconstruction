import StellarReconstruction.RadiusLaws
import StellarReconstruction.Comparison
import StellarReconstruction.String
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Section VI. The common exterior preserves the determinant that
measures the strict ordering at the stellar surface. Throughout, (X,P)
denotes the black-hole branch and (Y,Q) the stellar branch. -/

noncomputable section
namespace StellarReconstruction.ExteriorOrder

open MeasureTheory Set Filter Topology

/-- Exterior equation (18) with the two positive surface traces. -/
structure Branch (v ρ : ℝ → ℝ) (lam R : ℝ) (X P : ℝ → ℝ) : Prop where
  contX : ContinuousOn X (Ici R)
  contP : ContinuousOn P (Ici R)
  dX : ∀ r, R < r → HasDerivAt X (P r / v r ^ 2) r
  dP : ∀ r, R < r → HasDerivAt P (lam * (v r / ρ r) ^ 2 * X r) r
  xR : 0 < X R
  pR : 0 < P R

/-- All information needed after the two branches reach the common exterior. -/
structure Ordered (v ρ : ℝ → ℝ) (lam R : ℝ) (X P Y Q : ℝ → ℝ) : Prop where
  angular : 0 < lam
  radius : ∀ r, R ≤ r → 0 < ρ r
  hole : Branch v ρ lam R X P
  star : Branch v ρ lam R Y Q
  det : 0 < P R * Y R - Q R * X R

variable {v ρ X P Y Q : ℝ → ℝ} {lam R r : ℝ}

theorem branch_positive (hl : 0 < lam) (h : Branch v ρ lam R X P) (hr : R ≤ r) :
    0 < X r ∧ 0 < P r :=
  StringModel.propagate_positive hr hl.le h.xR h.pR
    (h.contX.mono Icc_subset_Ici_self) (h.contP.mono Icc_subset_Ici_self)
    (fun s hs => h.dX s hs.1) (fun s hs => h.dP s hs.1)

/-- The positive amplitude factors and the common radial scale let us
convert the strict slope gap into a positive determinant. -/
theorem from_surface (hl : 0 < lam) (hρ : ∀ r, R ≤ r → 0 < ρ r)
    (hb : Branch v ρ lam R X P) (hs : Branch v ρ lam R Y Q)
    (gap : ρ R * Q R / Y R < ρ R * P R / X R) : Ordered v ρ lam R X P Y Q := by
  rw [div_lt_div_iff₀ hs.xR hb.xR, mul_assoc, mul_assoc] at gap
  exact ⟨hl, hρ, hb, hs, sub_pos.mpr (lt_of_mul_lt_mul_left gap (hρ R le_rfl).le)⟩

/-- Apply the interior strict comparison to a matched annulus whose outer
endpoint is identified with the two surface slopes. The interior coordinate
is log radius. The exterior coordinate is areal radius. -/
theorem from_annulus {a b : ℝ} {s : ℝ → Comparison.Sphere} {T : ℝ → ℝ}
    (hl : 0 < lam) (hab : a < b)
    (matched : ∀ x ∈ Ioo a b, (s x).Matched lam)
    (hU : ContinuousOn (fun x => (s x).U) (Icc a b))
    (hT : ContinuousOn T (Icc a b))
    (hk : ContinuousOn (fun x => (s x).coeff (T x)) (Icc a b))
    (dU : ∀ x ∈ Ioo a b, HasDerivAt (fun t => (s t).U) ((s x).trialRate lam) x)
    (dT : ∀ x ∈ Ioo a b, HasDerivAt T ((s x).starRate lam (T x)) x)
    (init : T a ≤ (s a).U)
    (hρ : ∀ r, R ≤ r → 0 < ρ r)
    (hb : Branch v ρ lam R X P) (hs : Branch v ρ lam R Y Q)
    (traceB : (s b).U = ρ R * P R / X R) (traceS : T b = ρ R * Q R / Y R) :
    Ordered v ρ lam R X P Y Q := by
  apply from_surface hl hρ hb hs
  rw [← traceB, ← traceS]
  exact Comparison.strict_surface hl hab matched hU hT hk dU dT init

theorem determinant (h : Ordered v ρ lam R X P Y Q) (hr : R ≤ r) :
    P r * Y r - Q r * X r = P R * Y R - Q R * X R :=
  StringModel.wronskian_invariant hr
    (h.hole.contX.mono Icc_subset_Ici_self) (h.hole.contP.mono Icc_subset_Ici_self)
    (h.star.contX.mono Icc_subset_Ici_self) (h.star.contP.mono Icc_subset_Ici_self)
    (fun s hs => h.hole.dX s hs.1) (fun s hs => h.hole.dP s hs.1)
    (fun s hs => h.star.dX s hs.1) (fun s hs => h.star.dP s hs.1)

/-- The gap remains strict at every finite exterior sphere, Eq. (30). -/
theorem finite_order (h : Ordered v ρ lam R X P Y Q) (hr : R ≤ r) :
    0 < ρ r * Q r / Y r ∧ ρ r * Q r / Y r < ρ r * P r / X r := by
  have hx := (branch_positive h.angular h.hole hr).1
  obtain ⟨hy, hq⟩ := branch_positive h.angular h.star hr
  refine ⟨div_pos (mul_pos (h.radius r hr) hq) hy, ?_⟩
  rw [div_lt_div_iff₀ hy hx, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left (sub_pos.mp (h.det.trans_eq (determinant h hr).symm))
    (h.radius r hr)

/-- A limit of strict inequalities alone would give a weak inequality.
The determinant at infinity is exactly the positive determinant at R. -/
theorem ads_order (h : Ordered v ρ lam R X P Y Q) {L x p y q : ℝ}
    (hL : 0 < L) (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (tx : Tendsto X atTop (𝓝 x)) (tp : Tendsto P atTop (𝓝 p))
    (ty : Tendsto Y atTop (𝓝 y)) (tq : Tendsto Q atTop (𝓝 q)) :
    0 < L * q / y ∧ L * q / y < L * p / x := by
  have ht : Tendsto (fun _ : ℝ => P R * Y R - Q R * X R) atTop (𝓝 (p * y - q * x)) := by
    refine ((tp.mul ty).sub (tq.mul tx)).congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    exact determinant h hr
  have hd := tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨div_pos (mul_pos hL hq) hy, ?_⟩
  rw [div_lt_div_iff₀ hy hx, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left (sub_pos.mp (h.det.trans_eq hd.symm)) hL

/-- In the flat basis suppose the growing column is the regular black-hole
solution and the decaying column has positive amplitude D and negative flux E
at one exterior sphere. Both stellar coefficients are then strictly positive. -/
theorem flat_order (h : Ordered v ρ lam R X P Y Q) (hr : R ≤ r) {D E aP aQ : ℝ}
    (hD : 0 < D) (hE : E < 0)
    (ex : Y r = aP * X r + aQ * D) (ep : Q r = aP * P r + aQ * E) :
    0 < aP ∧ 0 < aQ ∧ 0 < aQ / (2 * aP) := by
  obtain ⟨hx, hp⟩ := branch_positive h.angular h.hole hr
  have hq := (branch_positive h.angular h.star hr).2
  have hd : 0 < P r * D - E * X r :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos hE hx).trans (mul_pos hp hD))
  have he : aQ * (P r * D - E * X r) = P r * Y r - Q r * X r := by
    rw [ex, ep]
    ring
  have hQ : 0 < aQ := pos_of_mul_pos_left
    (h.det.trans_eq ((determinant h hr).symm.trans he.symm)) hd.le
  have hP : 0 < aP := by
    rw [ep] at hq
    have hn := mul_neg_of_pos_of_neg hQ hE
    exact pos_of_mul_pos_left (by linarith : 0 < aP * P r) hp.le
  exact ⟨hP, hQ, div_pos hQ (by positivity)⟩

/-- Sum of the nonnegative off-diagonal entries in the exterior system. -/
def rate (v ρ : ℝ → ℝ) (lam r : ℝ) : ℝ := (v r ^ 2)⁻¹ + lam * (v r / ρ r) ^ 2

/-- A scalar integral bound on the growth of the two modes. -/
theorem growth (hl : 0 < lam) (h : Branch v ρ lam R X P)
    (hc : ContinuousOn (rate v ρ lam) (Ioi R))
    (hi : IntegrableOn (rate v ρ lam) (Ioi R)) (hr : R ≤ r) :
    X r + P r ≤ Real.exp (Real.log (X R + P R) + ∫ s in Ioi R, rate v ρ lam s) := by
  let c := rate v ρ lam
  let J := fun s => ∫ t in R..s, c t
  have hc' : ContinuousOn J (Ici R) := by
    have ht : ContinuousOn (fun _ : ℝ => ∫ s in Ioi R, c s) (Ici R) := continuousOn_const
    refine (ht.sub hi.continuousOn_Ici_primitive_Ioi).congr ?_
    intro s hs
    exact (intervalIntegral.integral_Ioi_sub_Ioi hi hs).symm
  have hp (s : ℝ) (hs : R ≤ s) : 0 < X s + P s :=
    add_pos (branch_positive hl h hs).1 (branch_positive hl h hs).2
  have hm : MonotoneOn (fun s => J s - Real.log (X s + P s)) (Ici R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => c s - (P s / v s ^ 2 + lam * (v s / ρ s) ^ 2 * X s) / (X s + P s))
      (convex_Ici R)
      (hc'.sub ((h.contX.fun_add h.contP).log (fun s hs => (hp s hs).ne'))) ?_ ?_
    · intro s hs
      rw [interior_Ici, mem_Ioi] at hs
      have hjs : HasDerivAt J (c s) s := intervalIntegral.integral_hasDerivAt_right
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr
          (hi.mono_set Ioc_subset_Ioi_self))
        (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hc.continuousAt (Ioi_mem_nhds hs))
      exact (hjs.fun_sub (((h.dX s hs).fun_add (h.dP s hs)).log
        (hp s hs.le).ne')).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici, mem_Ioi] at hs
      obtain ⟨hx, hq⟩ := branch_positive hl h hs.le
      rw [sub_nonneg, div_le_iff₀ (hp s hs.le), div_eq_mul_inv]
      unfold c rate
      have h1 : 0 ≤ (v s ^ 2)⁻¹ * X s := by positivity
      have h2 : 0 ≤ lam * (v s / ρ s) ^ 2 * P s := by positivity
      linarith only [h1, h2]
  have hsub := hm (mem_Ici.mpr le_rfl) hr hr
  have h0 : J R = 0 := intervalIntegral.integral_same
  have ht : J r ≤ ∫ s in Ioi R, rate v ρ lam s := by
    rw [show J r = _ from intervalIntegral.integral_of_le hr]
    exact setIntegral_mono_set hi (Eventually.of_forall (fun s =>
      show 0 ≤ rate v ρ lam s by unfold rate; positivity)) Ioc_subset_Ioi_self.eventuallySubset
  apply (Real.log_le_iff_le_exp (hp r hr)).mp
  linarith only [hsub, h0, ht]

theorem limit_of_monotone {f : ℝ → ℝ} {M : ℝ} (hf : MonotoneOn f (Ici R))
    (hp : 0 < f R) (hb : ∀ s, R ≤ s → f s ≤ M) :
    ∃ x : ℝ, 0 < x ∧ Tendsto f atTop (𝓝 x) := by
  let g := fun s => f (max R s)
  have hg : Monotone g := fun a b hab =>
    hf (le_max_left R a) (le_max_left R b) (max_le_max_left R hab)
  have hm : BddAbove (range g) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hb _ (le_max_left _ _)
  have ht : Tendsto f atTop (𝓝 (⨆ i, g i)) := by
    refine (tendsto_atTop_ciSup hg hm).congr' ?_
    filter_upwards [eventually_ge_atTop R] with s hs
    simp [g, max_eq_right hs]
  refine ⟨_, hp.trans_le (ge_of_tendsto ht ?_), ht⟩
  filter_upwards [eventually_ge_atTop R] with s hs
  exact hf (mem_Ici.mpr le_rfl) hs hs

/-- The finite positive limits needed in AdS follow from integrability
of the exterior coefficients and positivity at the surface. -/
theorem branch_limits (hl : 0 < lam) (h : Branch v ρ lam R X P)
    (hc : ContinuousOn (rate v ρ lam) (Ioi R))
    (hi : IntegrableOn (rate v ρ lam) (Ioi R)) :
    ∃ x p : ℝ, 0 < x ∧ 0 < p ∧ Tendsto X atTop (𝓝 x) ∧ Tendsto P atTop (𝓝 p) := by
  have mx : MonotoneOn X (Ici R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => P s / v s ^ 2)
      (convex_Ici R) h.contX ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (h.dX s hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici, mem_Ioi] at hs
      exact div_nonneg (branch_positive hl h hs.le).2.le (sq_nonneg _)
  have mp : MonotoneOn P (Ici R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => lam * (v s / ρ s) ^ 2 * X s) (convex_Ici R) h.contP ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (h.dP s hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici, mem_Ioi] at hs
      exact mul_nonneg (mul_nonneg hl.le (sq_nonneg _)) (branch_positive hl h hs.le).1.le
  let M := Real.exp (Real.log (X R + P R) + ∫ s in Ioi R, rate v ρ lam s)
  obtain ⟨x, hx, tx⟩ := limit_of_monotone (M := M) mx h.xR (fun s hs =>
    (le_add_of_nonneg_right (branch_positive hl h hs).2.le).trans (growth hl h hc hi hs))
  obtain ⟨p, hp, tp⟩ := limit_of_monotone (M := M) mp h.pR (fun s hs =>
    (le_add_of_nonneg_left (branch_positive hl h hs).1.le).trans (growth hl h hc hi hs))
  exact ⟨x, p, hx, hp, tx, tp⟩

/-- Strict ordering at the AdS boundary, without any restriction on M/L.
Only the exterior coefficient regularity and integrability are required
in addition to the surface comparison and exterior branch equations. -/
theorem ads_from_integrability (h : Ordered v ρ lam R X P Y Q) {L : ℝ} (hL : 0 < L)
    (hc : ContinuousOn (rate v ρ lam) (Ioi R))
    (hi : IntegrableOn (rate v ρ lam) (Ioi R)) :
    ∃ x p y q : ℝ, 0 < x ∧ 0 < p ∧ 0 < y ∧ 0 < q ∧
      Tendsto X atTop (𝓝 x) ∧ Tendsto P atTop (𝓝 p) ∧
      Tendsto Y atTop (𝓝 y) ∧ Tendsto Q atTop (𝓝 q) ∧
      0 < L * q / y ∧ L * q / y < L * p / x := by
  obtain ⟨x, p, hx, hp, tx, tp⟩ := branch_limits h.angular h.hole hc hi
  obtain ⟨y, q, hy, hq, ty, tq⟩ := branch_limits h.angular h.star hc hi
  exact ⟨x, p, y, q, hx, hp, hy, hq, tx, tp, ty, tq, ads_order h hL hx hy hq tx tp ty tq⟩

/-- Schwarzschild–AdS coefficients in areal radius, with a = 1/L². -/
def adsV (M a r : ℝ) : ℝ := (M / r + a * r ^ 2) / Real.sqrt (RadiusLaws.q M a r)
def adsRho (M a r : ℝ) : ℝ := r * Real.sqrt (RadiusLaws.q M a r)

variable {M a : ℝ}

theorem ads_rate_cont (hM : 0 < M) (ha : 0 < a) (hR : 0 < R)
    (hq : 0 < RadiusLaws.q M a R) :
    ContinuousOn (rate (adsV M a) (adsRho M a) lam) (Ioi R) := by
  have hr (r : ℝ) (h : r ∈ Ioi R) : 0 < r := hR.trans h
  have hd (r : ℝ) (h : r ∈ Ioi R) : 0 < Real.sqrt (RadiusLaws.q M a r) :=
    Real.sqrt_pos.mpr (RadiusLaws.exterior_positive hM ha hR hq (mem_Ioi.mp h).le)
  have hc : ContinuousOn (RadiusLaws.q M a) (Ioi R) :=
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun r h => (hr r h).ne'))).add (continuousOn_const.mul (continuousOn_id.pow 2))
  have hv : ContinuousOn (adsV M a) (Ioi R) :=
    ((continuousOn_const.div continuousOn_id (fun r h => (hr r h).ne')).add
      (continuousOn_const.mul (continuousOn_id.pow 2))).div hc.sqrt (fun r h => (hd r h).ne')
  have hp : ContinuousOn (adsRho M a) (Ioi R) := continuousOn_id.mul hc.sqrt
  have hv' (r : ℝ) (h : r ∈ Ioi R) : 0 < adsV M a r := by
    have := hr r h
    exact div_pos (by positivity) (hd r h)
  exact ((hv.pow 2).inv₀ (fun r h => pow_ne_zero _ (hv' r h).ne')).add
    (continuousOn_const.mul ((hv.div hp (fun r h => (mul_pos (hr r h) (hd r h)).ne')).pow 2))

/-- The two off-diagonal entries are O(r⁻²), with constants valid even
for surfaces below 2M. The only horizon condition is q(R) > 0. -/
theorem ads_rate_integrable (hM : 0 < M) (ha : 0 < a) (hR : 0 < R)
    (hq : 0 < RadiusLaws.q M a R) (hl : 0 < lam) :
    IntegrableOn (rate (adsV M a) (adsRho M a) lam) (Ioi R) := by
  let c := min a (RadiusLaws.q M a R / R ^ 2)
  let d := 1 / R ^ 2 + a
  let e := M / R / R ^ 2 + a
  have hc : 0 < c := lt_min ha (by positivity)
  have hcR : c * R ^ 2 ≤ RadiusLaws.q M a R :=
    (le_div_iff₀ (by positivity : 0 < R ^ 2)).mp (min_le_right _ _)
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR
  apply (hi.const_mul (d / a ^ 2 + lam * (e / c) ^ 2)).mono'
    ((ads_rate_cont hM ha hR hq).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hx
  have hr := (mem_Ioi.mp hx).le
  have hp := hR.trans_le hr
  have hqr := RadiusLaws.exterior_positive hM ha hR hq hr
  have hcr := RadiusLaws.exterior_lower hM hR (min_le_left _ _) hcR hr
  have hrr := pow_le_pow_left₀ hR.le hr 2
  have hd : RadiusLaws.q M a r ≤ d * r ^ 2 := by
    have hu := mul_le_mul_of_nonneg_left hrr (by positivity : 0 ≤ 1 / R ^ 2)
    rw [one_div, inv_mul_cancel₀ (by positivity : R ^ 2 ≠ 0)] at hu
    unfold RadiusLaws.q d
    rw [one_div]
    linarith only [hu, show 0 < 2 * M / r by positivity]
  have he : M / r + a * r ^ 2 ≤ e * r ^ 2 := by
    have hu := mul_le_mul_of_nonneg_left hrr (by positivity : 0 ≤ M / R / R ^ 2)
    rw [div_mul_cancel₀ _ (by positivity : R ^ 2 ≠ 0)] at hu
    unfold e
    linarith only [hu, div_le_div_of_nonneg_left hM.le hR hr]
  have hpos : 0 < M / r + a * r ^ 2 := by positivity
  have hv : (adsV M a r ^ 2)⁻¹ ≤ d / a ^ 2 * (r ^ 2)⁻¹ := by
    rw [adsV, div_pow, Real.sq_sqrt hqr.le, inv_div]
    calc
      _ ≤ d * r ^ 2 / (a * r ^ 2) ^ 2 := div_le_div₀
        (by unfold d; positivity) hd (by positivity)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity : 0 ≤ M / r)) 2)
      _ = _ := by field_simp
  have ht : (adsV M a r / adsRho M a r) ^ 2 ≤ (e / c) ^ 2 * (r ^ 2)⁻¹ := by
    have hsplit : adsV M a r / adsRho M a r =
        ((M / r + a * r ^ 2) / RadiusLaws.q M a r) / r := by
      rw [adsV, adsRho, div_div, div_div, mul_comm r (Real.sqrt _), ← mul_assoc,
        ← pow_two, Real.sq_sqrt hqr.le]
    have hu : (M / r + a * r ^ 2) / RadiusLaws.q M a r ≤ e / c := by
      calc
        _ ≤ e * r ^ 2 / (c * r ^ 2) := div_le_div₀ (by unfold e; positivity) he (by positivity) hcr
        _ = _ := by field_simp
    rw [hsplit, div_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos hpos hqr).le hu 2) (by positivity)
  rw [rate, Real.norm_of_nonneg (by positivity), Real.rpow_neg hp.le, Real.rpow_two,
    add_mul, mul_assoc lam]
  exact add_le_add hv (mul_le_mul_of_nonneg_left ht hl.le)

/-- No smallness hypothesis on M/L enters the exterior limit. -/
theorem ads_all_mass {L : ℝ} (hM : 0 < M) (hL : 0 < L) (hR : 0 < R)
    (hq : 0 < RadiusLaws.q M (1 / L ^ 2) R)
    (h : Ordered (adsV M (1 / L ^ 2)) (adsRho M (1 / L ^ 2)) lam R X P Y Q) :
    ∃ x p y q : ℝ, 0 < x ∧ 0 < p ∧ 0 < y ∧ 0 < q ∧
      Tendsto X atTop (𝓝 x) ∧ Tendsto P atTop (𝓝 p) ∧
      Tendsto Y atTop (𝓝 y) ∧ Tendsto Q atTop (𝓝 q) ∧
      0 < L * q / y ∧ L * q / y < L * p / x :=
  ads_from_integrability h hL (ads_rate_cont hM (by positivity) hR hq)
    (ads_rate_integrable hM (by positivity) hR hq h.angular)

end StellarReconstruction.ExteriorOrder
