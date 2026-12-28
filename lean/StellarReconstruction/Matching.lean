import StellarReconstruction.Comparison
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination

/-! Section VI B. Choose the unique positive vacuum branch by matching
A. Using A and d to parameterize the trial mass avoids differentiating
the separate stellar fields H and w across a density step. -/

noncomputable section
namespace StellarReconstruction.Matching

open Comparison Filter Topology Set

structure FluidPoint (r m d H w P : ℝ) : Prop where
  radius : 0 < r
  mass : 0 ≤ m
  cosm : 0 ≤ d
  metric : 0 < H
  slope : 0 < w
  pressure : 0 ≤ P
  radial : H ^ 2 = 1 + d - 2 * (m / r)
  hydro : H * w = m / r + d + P

/-- Vacuum relations at the same radius and prescribed value of A. -/
structure Trial (r d A μ h v : ℝ) : Prop where
  metric : 0 < h
  slope : 0 < v
  radial : h ^ 2 = 1 + d - 2 * (μ / r)
  hydro : h * v = μ / r + d
  matchA : h + v = A

def trialV (A d : ℝ) := Real.sqrt (A ^ 2 - 1 - 3 * d)
def trialH (A d : ℝ) := A - trialV A d
def trialMass (r d A : ℝ) := r * (1 + d - trialH A d ^ 2) / 2

variable {r m d H w P A μ h v : ℝ}

theorem constraint (p : FluidPoint r m d H w P) :
    (H + w) ^ 2 - 1 - 3 * d = w ^ 2 + 2 * P := by
  linear_combination p.radial + 2 * p.hydro

theorem match_v (p : FluidPoint r m d H w P) :
    trialV (H + w) d = Real.sqrt (w ^ 2 + 2 * P) := by
  rw [trialV, constraint p]

/-- The construction stays strictly outside the trial horizon. -/
theorem match_exists (p : FluidPoint r m d H w P) :
    Trial r d (H + w) (trialMass r d (H + w)) (trialH (H + w) d) (trialV (H + w) d) := by
  have hw := p.slope
  have hh := p.metric
  have hp := p.pressure
  have hr := p.radius
  have hv : 0 < trialV (H + w) d := by rw [match_v p]; positivity
  have hs : trialV (H + w) d ^ 2 = (H + w) ^ 2 - 1 - 3 * d :=
    Real.sq_sqrt (by rw [constraint p]; positivity)
  have hlt : trialV (H + w) d < H + w := by
    apply (sq_lt_sq₀ hv.le (add_pos hh hw).le).mp
    linarith [p.cosm]
  have hm : trialMass r d (H + w) / r = (1 + d - trialH (H + w) d ^ 2) / 2 := by
    unfold trialMass
    field_simp
  refine ⟨sub_pos.mpr hlt, hv, ?_, ?_, sub_add_cancel _ _⟩
  · rw [hm]
    ring
  · rw [hm, trialH]
    linear_combination -hs / 2

theorem vacuum_constraint (t : Trial r d A μ h v) : v ^ 2 = A ^ 2 - 1 - 3 * d := by
  rw [← t.matchA]
  linear_combination -t.radial - 2 * t.hydro

/-- Uniqueness of the mass and both positive radial factors, without
an inverse function theorem or a choice of branch at a horizon. -/
theorem match_unique (hr : 0 < r) (t : Trial r d A μ h v) :
    μ = trialMass r d A ∧ h = trialH A d ∧ v = trialV A d := by
  have hv : v = trialV A d := by rw [trialV, ← vacuum_constraint t, Real.sqrt_sq t.slope.le]
  have hh : h = trialH A d := by rw [trialH, ← hv, ← t.matchA, add_sub_cancel_right]
  refine ⟨?_, hh, hv⟩
  rw [trialMass, ← hh, t.radial]
  field_simp
  ring

theorem interior (p : FluidPoint r m d H w P) (t : Trial r d (H + w) μ h v) (hp : 0 < P) :
    m < μ ∧ H - h = v - w ∧ 0 < H - h ∧ H - h < v := by
  have hs := (vacuum_constraint t).trans (constraint p)
  have hv : w < v := (sq_lt_sq₀ p.slope.le t.slope.le).mp (by linarith)
  have hH : h < H := by linarith [t.matchA]
  have hsq := (sq_lt_sq₀ t.metric.le p.metric.le).mpr hH
  have hm : m / r < μ / r := by linarith [p.radial, t.radial]
  exact ⟨(div_lt_div_iff_of_pos_right p.radius).mp hm, by linarith [t.matchA],
    sub_pos.mpr hH, by linarith [t.matchA, p.slope]⟩

theorem surface (p : FluidPoint r m d H w 0) :
    trialMass r d (H + w) = m ∧ trialH (H + w) d = H ∧ trialV (H + w) d = w := by
  have t : Trial r d (H + w) m H w :=
    ⟨p.metric, p.slope, p.radial, by simpa using p.hydro, rfl⟩
  obtain ⟨hm, hh, hv⟩ := match_unique p.radius t
  exact ⟨hm.symm, hh.symm, hv.symm⟩

/-- Supply precisely the pointwise geometric inputs used by the strict
comparison, once the vacuum signs from Section VI A are available. -/
theorem matched {s : Comparison.Sphere} {lam : ℝ}
    (p : FluidPoint r m s.d s.H s.w s.P) (hp : 0 < s.P)
    (t : Trial r s.d (s.H + s.w) μ s.h s.v) (hy : 0 < s.y) (hQ : 1 < s.Q)
    (hZ : 0 ≤ Comparison.Z lam s.h s.v s.y s.Q) : s.Matched lam := by
  have hμ := p.mass.trans (interior p t hp).1.le
  exact ⟨t.metric, t.slope, p.metric, p.slope, hy, p.cosm,
    by rw [t.hydro]; exact le_add_of_nonneg_left (div_nonneg hμ p.radius.le),
    by rw [p.radial]; linarith [div_nonneg p.mass p.radius.le],
    hp, t.matchA, (vacuum_constraint t).trans (constraint p), hQ, hZ⟩

/-- Vacuum metric and A at fixed r,d, as functions of the vacuum mass. -/
def vacuumH (r d μ : ℝ) := Real.sqrt (1 + d - 2 * (μ / r))
def vacuumA (r d μ : ℝ) := vacuumH r d μ + (μ / r + d) / vacuumH r d μ

theorem metric_partial (hr : 0 < r) (t : Trial r d A μ h v) :
    vacuumH r d μ = h ∧ HasDerivAt (vacuumH r d) (-(1 / (r * h))) μ := by
  have he : vacuumH r d μ = h := by rw [vacuumH, ← t.radial, Real.sqrt_sq t.metric.le]
  have hd := (((hasDerivAt_id' μ).div_const r).const_mul 2).const_sub (1 + d)
  have hn : 1 + d - 2 * (μ / r) ≠ 0 := by rw [← t.radial]; exact pow_ne_zero _ t.metric.ne'
  refine ⟨he, (hd.sqrt hn).congr_deriv ?_⟩
  have hh := t.metric
  rw [← t.radial, Real.sqrt_sq hh.le]
  field_simp

theorem geometry_partial (hr : 0 < r) (t : Trial r d A μ h v) :
    vacuumA r d μ = A ∧ HasDerivAt (vacuumA r d) (v / (r * h ^ 2)) μ := by
  obtain ⟨he, hd⟩ := metric_partial hr t
  have hh := t.metric
  have hv : vacuumH r d μ ≠ 0 := he.trans_ne hh.ne'
  refine ⟨?_, (hd.fun_add ((((hasDerivAt_id' μ).div_const r).add_const d).fun_div hd hv)).congr_deriv ?_⟩
  · rw [vacuumA, he, ← t.hydro, mul_div_cancel_left₀ _ hh.ne', t.matchA]
  · rw [he, ← t.hydro]
    field_simp
    ring

/-- Differentiate the definition of Q in Eq. (31), using the mass
derivative of the metric. This fixes the vacuum partial derivative U_μ. -/
theorem slope_partial {U : ℝ → ℝ} {Q : ℝ} (hr : 0 < r) (t : Trial r d A μ h v)
    (hu : 0 < U μ) (hd : DifferentiableAt ℝ U μ)
    (hq : HasDerivAt (fun m => Real.log (U m / (r * vacuumH r d m))) (Q / (r * h ^ 2)) μ) :
    HasDerivAt U (U μ * (Q - 1) / (r * h ^ 2)) μ := by
  obtain ⟨he, dh⟩ := metric_partial hr t
  have hh := t.metric
  have hn : r * vacuumH r d μ ≠ 0 := by rw [he]; positivity
  have hd' := hd.hasDerivAt
  have e := ((hd'.fun_div (dh.const_mul r) hn).log (div_ne_zero hu.ne' hn)).unique hq
  rw [he] at e
  apply hd'.congr_deriv
  field_simp at e ⊢
  linarith only [e]

/-- At fixed radius, C = U_μ / A_μ is strictly positive by the Q sign. -/
theorem slope_ratio {U : ℝ → ℝ} {Q : ℝ} (hr : 0 < r) (t : Trial r d A μ h v)
    (hu : 0 < U μ) (hd : DifferentiableAt ℝ U μ) (hQ : 1 < Q)
    (hq : HasDerivAt (fun m => Real.log (U m / (r * vacuumH r d m))) (Q / (r * h ^ 2)) μ) :
    deriv U μ / deriv (vacuumA r d) μ = U μ / v * (Q - 1) ∧ 0 < U μ / v * (Q - 1) := by
  have hh := t.metric
  have hv := t.slope
  rw [(slope_partial hr t hu hd hq).deriv, (geometry_partial hr t).2.deriv]
  exact ⟨by field_simp, mul_pos (div_pos hu hv) (sub_pos.mpr hQ)⟩

variable {x : ℝ} {R D B : ℝ → ℝ}

/-- The trial metric along the matching path. The path coordinate is log r,
so D = a r² has derivative 2D and B is the stellar A. -/
theorem metric_rate {B' : ℝ} (t : Trial (R x) (D x) (B x) μ h v)
    (dD : HasDerivAt D (2 * D x) x) (dB : HasDerivAt B B' x) :
    HasDerivAt (fun z => trialH (B z) (D z)) ((3 * D x - h * B') / v) x := by
  have hv := t.slope
  have hn : B x ^ 2 - 1 - 3 * D x ≠ 0 := by
    rw [← vacuum_constraint t]
    exact pow_ne_zero _ hv.ne'
  have dV := (((dB.pow 2).sub_const 1).fun_sub (dD.const_mul 3)).sqrt hn
  refine (dB.fun_sub dV).congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [← vacuum_constraint t, Real.sqrt_sq hv.le, ← t.matchA]
  norm_num
  field_simp
  ring

/-- The trial mass is differentiable at every point where B and D are,
including an interface where the individual fields h̄ and v̄ may kink. -/
theorem mass_rate {B' : ℝ} (hr : 0 < R x) (t : Trial (R x) (D x) (B x) μ h v)
    (dR : HasDerivAt R (R x) x) (dD : HasDerivAt D (2 * D x) x)
    (dB : HasDerivAt B B' x) :
    HasDerivAt (fun z => trialMass (R z) (D z) (B z))
      (R x * h ^ 2 / v * (B' - F (B x) v / h)) x := by
  have dh := metric_rate t dD dB
  have hh := t.metric
  have hv := t.slope
  have e := (match_unique hr t).2.1
  have he : 1 + 3 * D x - h ^ 2 = 2 * h * v := by
    linarith only [t.radial, t.hydro]
  have hf : F (B x) v = 3 * D x - v ^ 2 := by
    unfold F
    linarith only [vacuum_constraint t]
  refine ((dR.fun_mul ((dD.const_add 1).fun_sub (dh.pow 2))).div_const 2).congr_deriv ?_
  simp only [Pi.pow_apply, ← e, hf]
  norm_num
  field_simp
  linear_combination v * he

/-- Chain rule along the trial path. The inputs are the vacuum radial
equation at fixed mass, the defining derivative of Q at fixed radius, and
the stellar rate of A. The derivative along the path is a conclusion. -/
theorem trial_rate {s : Comparison.Sphere} {lam : ℝ} {U : ℝ × ℝ → ℝ}
    (hr : 0 < R x) (t : Trial (R x) (D x) (B x) μ s.h s.v)
    (hy : 0 < s.y) (dR : HasDerivAt R (R x) x)
    (dD : HasDerivAt D (2 * D x) x) (dB : HasDerivAt B (F s.A s.w / s.H) x)
    (hu : U (R x, μ) = s.U) (hreg : DifferentiableAt ℝ U (R x, μ))
    (hrad : HasDerivAt (fun r => U (r, μ)) (G lam s.A s.U s.v / (R x * s.h)) (R x))
    (hq : HasDerivAt (fun m => Real.log (U (R x, m) / (R x * vacuumH (R x) (D x) m)))
      (s.Q / (R x * s.h ^ 2)) μ) :
    HasDerivAt (fun z => U (R z, trialMass (R z) (D z) (B z))) (s.trialRate lam) x := by
  let L := fderiv ℝ U (R x, μ)
  have hc : HasFDerivAt U L (R x, μ) := hreg.hasFDerivAt
  have hh := t.metric
  have hv := t.slope
  have he : B x = s.A := t.matchA.symm
  have hup : 0 < U (R x, μ) := by rw [hu, Comparison.Sphere.U]; positivity
  have h₁ : L (1, 0) = G lam s.A s.U s.v / (R x * s.h) :=
    (hc.comp_hasDerivAt_of_eq (R x)
      ((hasDerivAt_id' (R x)).prodMk (hasDerivAt_const (R x) μ)) rfl).unique hrad
  have hd : HasDerivAt (fun m => U (R x, m)) (L (0, 1)) μ :=
    hc.comp_hasDerivAt_of_eq μ ((hasDerivAt_const μ (R x)).prodMk (hasDerivAt_id' μ)) rfl
  have h₂ : L (0, 1) = s.U * (s.Q - 1) / (R x * s.h ^ 2) := by
    rw [← hu]
    exact hd.unique (slope_partial hr t hup hd.differentiableAt hq)
  have ht := mass_rate hr t dR dD dB
  have ee : (R x, μ) = (R x, trialMass (R x) (D x) (B x)) :=
    Prod.ext rfl (match_unique hr t).1
  have hlin (m : ℝ) : L (R x, m) = R x * L (1, 0) + m * L (0, 1) := by
    have e : (R x, m) = R x • ((1, 0) : ℝ × ℝ) + m • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine (hc.comp_hasDerivAt_of_eq x (dR.prodMk ht) ee).congr_deriv ?_
  rw [hlin, h₁, h₂, he, Comparison.Sphere.trialRate, Comparison.Sphere.C]
  field_simp

/-- Subtracting the stellar rate at the common slope produces exactly
the residual used in the comparison proof, before factorization. -/
theorem trial_residual {s : Comparison.Sphere} {lam : ℝ} (hh : 0 < s.h) (hH : 0 < s.H) :
    s.trialRate lam - s.starRate lam s.U =
      Comparison.residual lam s.A s.U s.C s.h s.v s.H s.w := by
  unfold Comparison.Sphere.trialRate Comparison.Sphere.starRate Comparison.residual
  field_simp
  ring

/-- Vacuum inputs on the explicitly chosen matching sphere. In particular
the radial equation is a partial derivative at fixed mass. -/
structure Point (s : Comparison.Sphere) (r m lam : ℝ) (U : ℝ × ℝ → ℝ) : Prop where
  stellar : FluidPoint r m s.d s.H s.w s.P
  interior : 0 < s.P
  metric : s.h = trialH (s.H + s.w) s.d
  slope : s.v = trialV (s.H + s.w) s.d
  ypos : 0 < s.y
  qgt : 1 < s.Q
  znonneg : 0 ≤ Comparison.Z lam s.h s.v s.y s.Q
  value : U (r, trialMass r s.d (s.H + s.w)) = s.U
  regular : DifferentiableAt ℝ U (r, trialMass r s.d (s.H + s.w))
  radial : HasDerivAt (fun t => U (t, trialMass r s.d (s.H + s.w)))
    (G lam s.A s.U s.v / (r * s.h)) r
  mass : HasDerivAt (fun m => Real.log (U (r, m) / (r * vacuumH r s.d m)))
    (s.Q / (r * s.h ^ 2)) (trialMass r s.d (s.H + s.w))

theorem point_trial {s : Comparison.Sphere} {lam : ℝ} {U : ℝ × ℝ → ℝ}
    (p : Point s r m lam U) :
    Trial r s.d (s.H + s.w) (trialMass r s.d (s.H + s.w)) s.h s.v := by
  rw [p.metric, p.slope]
  exact match_exists p.stellar

/-- Apply strict comparison on an annulus directly from the two vacuum
partials and stellar data. No trial mass or trial derivative is supplied. -/
theorem annulus {s : ℝ → Comparison.Sphere} {M T : ℝ → ℝ} {U : ℝ × ℝ → ℝ} {a b lam : ℝ}
    (hl : 0 < lam) (hab : a < b)
    (pts : ∀ x ∈ Ioo a b, Point (s x) (R x) (M x) lam U)
    (dR : ∀ x ∈ Ioo a b, HasDerivAt R (R x) x)
    (dD : ∀ x ∈ Ioo a b, HasDerivAt (fun z => (s z).d) (2 * (s x).d) x)
    (dA : ∀ x ∈ Ioo a b, HasDerivAt (fun z => (s z).H + (s z).w)
      (F (s x).A (s x).w / (s x).H) x)
    (hU : ContinuousOn (fun x => (s x).U) (Icc a b))
    (hT : ContinuousOn T (Icc a b))
    (hc : ContinuousOn (fun x => (s x).coeff (T x)) (Icc a b))
    (dT : ∀ x ∈ Ioo a b, HasDerivAt T ((s x).starRate lam (T x)) x)
    (init : T a ≤ (s a).U) : T b < (s b).U := by
  refine Comparison.strict_surface hl hab ?_ hU hT hc ?_ dT init
  · intro x hx
    have p := pts x hx
    exact matched p.stellar p.interior (point_trial p) p.ypos p.qgt p.znonneg
  · intro x hx
    have p := pts x hx
    have ht := trial_rate (s := s x) (U := U) (lam := lam)
      (D := fun z => (s z).d) (B := fun z => (s z).H + (s z).w)
      p.stellar.radius (point_trial p) p.ypos (dR x hx) (dD x hx) (dA x hx)
      p.value p.regular p.radial p.mass
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact (pts z hz).value.symm

end StellarReconstruction.Matching
