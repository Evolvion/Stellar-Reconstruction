import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The varying vacuum mass comparison in Section 6.

At the same areal radius let h,v denote the trial vacuum variables and
H,w the stellar ones. Here H is the barred h of Section 6, unrelated to
the metric perturbation in Section 2. The two sides have common A = h+v = H+w.
The trajectory theorem uses derivatives in the outward log-radius coordinate.
-/

noncomputable section
namespace StellarReconstruction.Comparison

/-- Geometry rate F in the outward depth derivative. -/
def F (A x : ℝ) : ℝ := A^2 - 1 - 2*x^2

/-- Tidal rate G evaluated at slope U. -/
def G (lam A U x : ℝ) : ℝ := lam*x^2 + A*U - U^2/x^2

/-- Excess of the trial vacuum rate at a common slope, Eq. (36). -/
def residual (lam A U C h v H w : ℝ) : ℝ :=
  (G lam A U v - C*F A v)/h - (G lam A U w - C*F A w)/H

/-- The factor left after dividing the excess by (H-h)/(h H). -/
def factor (lam A U C h v H w : ℝ) : ℝ :=
  lam*(A^2 - h*H) + A*U + C*(A^2 + 1 - 2*h*H) +
    U^2/v^2 * (h*(v+w)/w^2 - 1)

/-- The auxiliary variable of Eq. (31). -/
def Z (lam h v y Q : ℝ) : ℝ := v*Q - (y - lam/y) + h

variable {lam h v H w y Q d P : ℝ}

/-- The residual factors even at the free surface, where H = h. -/
theorem residual_factor (lam U C : ℝ) (hh : 0 < h) (hv : 0 < v)
    (hH : 0 < H) (hw : 0 < w) (matchA : h + v = H + w) :
    residual lam (h+v) U C h v H w =
      (H-h)/(h*H) * factor lam (h+v) U C h v H w := by
  unfold residual factor G F
  field_simp
  rw [show H = h + v - w by linarith only [matchA]]
  ring

/-- A positive-term refinement of Eq. (39). This keeps the exact remainder
from changing the last inverse square in Eq. (37). -/
theorem factor_split (lam Q : ℝ) (hw : 0 < w) (hy : 0 < y)
    (matchA : h + v = H + w) :
    factor lam (h+v) (v^2*y) (v^2*y/v*(Q-1)) h v H w =
    v*y * (v*Z lam h v y Q + h*(2*y + lam/y) +
      (2*h*v + 1 - H^2 + (H-h)^2)*(Q-1)) +
    lam*h*w + v*y^2*h*(v-w)*(v+2*w)/w^2 := by
  unfold factor Z
  field_simp
  rw [show H = h + v - w by linarith only [matchA]]
  ring

/-- Strict sign at a matched sphere. The mass hypotheses used here are
d ≤ hv and H² ≤ 1+d, consequences of nonnegative enclosed masses.
The pressure supplies the strict separation v > w. -/
theorem residual_pos (hl : 0 < lam) (hh : 0 < h) (hv : 0 < v)
    (hH : 0 < H) (hw : 0 < w) (hy : 0 < y) (hd : 0 ≤ d)
    (hV : d ≤ h*v) (hS : H^2 ≤ 1+d) (hP : 0 < P)
    (matchA : h + v = H + w) (pressure : v^2 = w^2 + 2*P)
    (hQ : 1 < Q) (hZ : 0 ≤ Z lam h v y Q) :
    0 < residual lam (h+v) (v^2*y) (v^2*y/v*(Q-1)) h v H w := by
  have hwv : 0 < v-w := by
    by_contra! hle
    have hsq := pow_le_pow_left₀ hv.le (show v ≤ w by linarith only [hle]) 2
    linarith only [hsq, pressure, hP]
  have hdiff : 0 < H-h := by linarith only [matchA, hwv]
  have hc : 0 ≤ 2*h*v + 1 - H^2 + (H-h)^2 := by
    linarith only [hV, hS, hd, sq_nonneg (H-h)]
  have hq : 0 < Q-1 := sub_pos.mpr hQ
  rw [residual_factor _ _ _ hh hv hH hw matchA, factor_split _ _ hw hy matchA]
  positivity

/-- Pointwise values on the trial vacuum and stellar trajectories. -/
structure Sphere where
  h : ℝ
  v : ℝ
  H : ℝ
  w : ℝ
  y : ℝ
  Q : ℝ
  d : ℝ
  P : ℝ

/-- Hypotheses inside the fluid, including the two vacuum signs. -/
structure Sphere.Matched (s : Sphere) (lam : ℝ) : Prop where
  hpos : 0 < s.h
  vpos : 0 < s.v
  Hpos : 0 < s.H
  wpos : 0 < s.w
  ypos : 0 < s.y
  dnonneg : 0 ≤ s.d
  vacuumMass : s.d ≤ s.h*s.v
  starMass : s.H^2 ≤ 1+s.d
  pressure : 0 < s.P
  geometry : s.h + s.v = s.H + s.w
  constraint : s.v^2 = s.w^2 + 2*s.P
  Qgt : 1 < s.Q
  Znonneg : 0 ≤ Z lam s.h s.v s.y s.Q

def Sphere.A (s : Sphere) : ℝ := s.h + s.v

def Sphere.U (s : Sphere) : ℝ := s.v^2*s.y

def Sphere.C (s : Sphere) : ℝ := s.U/s.v*(s.Q-1)

/-- The chain rule contribution from the varying mass is the second summand. -/
def Sphere.trialRate (s : Sphere) (lam : ℝ) : ℝ :=
  G lam s.A s.U s.v / s.h + s.C * (F s.A s.w / s.H - F s.A s.v / s.h)

def Sphere.starRate (s : Sphere) (lam T : ℝ) : ℝ :=
  G lam s.A T s.w / s.H

def Sphere.coeff (s : Sphere) (T : ℝ) : ℝ :=
  (s.A - (s.U + T)/s.w^2) / s.H

/-- Exact first-order equation for the gap, including the varying mass. -/
theorem gap_identity (s : Sphere) (lam T : ℝ) :
    s.trialRate lam - s.starRate lam T =
      residual lam s.A s.U s.C s.h s.v s.H s.w + s.coeff T * (s.U - T) := by
  unfold Sphere.trialRate Sphere.starRate residual Sphere.coeff G
  ring

open Set

/-- On a closed interval with continuous linear coefficient a strictly positive
source makes the gap positive at the outer endpoint, even from equality at
the inner endpoint. No derivative assumptions are used at either endpoint. -/
theorem positive_forcing {a b : ℝ} {gap k source : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn gap (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hinit : 0 ≤ gap a)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt gap (source t + k t * gap t) t)
    (hs : ∀ t ∈ Ioo a b, 0 < source t) :
    0 < gap b := by
  let c := IccExtend hab.le ((Icc a b).domRestrict k)
  have hc : Continuous c := (continuousOn_iff_continuous_domRestrict.mp hk).Icc_extend'
  let J := fun x => ∫ t in a..x, c t
  have dj (x : ℝ) : HasDerivAt J (c x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let weight := fun x => Real.exp (-J x)
  have hw : Continuous weight :=
    continuous_iff_continuousAt.mpr (fun x => (dj x).neg.exp.continuousAt)
  have dw (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun x => weight x * gap x) (weight t * source t) t := by
    have e : c t = k t := IccExtend_of_mem hab.le ((Icc a b).domRestrict k) (Ioo_subset_Icc_self ht)
    have dw' : HasDerivAt weight (weight t * (-k t)) t := by
      rw [← e]
      exact (dj t).neg.exp
    convert dw'.fun_mul (hd t ht) using 1
    ring
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope
    (fun x => weight x * gap x) (fun x => weight x * source x)
    hab (hw.continuousOn.fun_mul hg) dw
  have pos : 0 < (weight b * gap b - weight a * gap a)/(b-a) :=
    (mul_pos (Real.exp_pos _) (hs t ht)).trans_eq eq
  rw [lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at pos
  have gain := sub_pos.mp pos
  exact pos_of_mul_pos_right ((mul_nonneg (Real.exp_pos _).le hinit).trans_lt gain)
    (Real.exp_pos _).le

/-- Strict comparison on a finite annulus in log radius. The hypotheses assume
the transformed flow and the vacuum signs, but no comparison of the two slopes
except at the initial sphere. The outer endpoint may be the free surface. -/
theorem strict_surface {a b : ℝ} {s : ℝ → Sphere} {T : ℝ → ℝ}
    (hl : 0 < lam) (hab : a < b)
    (matched : ∀ x ∈ Ioo a b, (s x).Matched lam)
    (hU : ContinuousOn (fun x => (s x).U) (Icc a b))
    (hT : ContinuousOn T (Icc a b))
    (hk : ContinuousOn (fun x => (s x).coeff (T x)) (Icc a b))
    (dU : ∀ x ∈ Ioo a b, HasDerivAt (fun t => (s t).U) ((s x).trialRate lam) x)
    (dT : ∀ x ∈ Ioo a b, HasDerivAt T ((s x).starRate lam (T x)) x)
    (init : T a ≤ (s a).U) :
    T b < (s b).U := by
  let R := fun x => residual lam (s x).A (s x).U (s x).C (s x).h (s x).v (s x).H (s x).w
  apply sub_pos.mp
  apply positive_forcing (gap := fun x => (s x).U - T x) (source := R)
    hab (hU.fun_sub hT) hk (sub_nonneg.mpr init)
  · intro x hx
    have rate := (dU x hx).fun_sub (dT x hx)
    rw [gap_identity] at rate
    exact rate
  · intro x hx
    have m := matched x hx
    exact residual_pos hl m.hpos m.vpos m.Hpos m.wpos m.ypos m.dnonneg m.vacuumMass
      m.starMass m.pressure m.geometry m.constraint m.Qgt m.Znonneg

/-- A coefficient bounded from above can be singular at the initial endpoint.
From the last nonnegative value to a hypothetical negative endpoint, an
exponential weight makes the derivative nonnegative. -/
theorem nonneg_from_upper_bound {a b k : ℝ} {z f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn z (Icc a b)) (ha : 0 ≤ z a)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt z (f t) t)
    (hf : ∀ t ∈ Ioo a b, z t < 0 → k*z t ≤ f t) :
    0 ≤ z b := by
  by_contra! hneg
  have comp : IsCompact (Icc a b ∩ z ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨x, ⟨⟨hax, hxb⟩, hx⟩, last⟩ :=
    comp.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  change 0 ≤ z x at hx
  have lt : x < b := lt_of_le_of_ne hxb (by rintro rfl; exact hneg.not_ge hx)
  have incl : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hax
  have sub : Ioo x b ⊆ Ioo a b := fun _ h => ⟨hax.trans_lt h.1, h.2⟩
  let W := fun t => Real.exp (-k*t)
  have dw (t : ℝ) : HasDerivAt W (W t * -k) t := by
    simpa only [W, mul_one] using ((hasDerivAt_id' t).const_mul (-k)).exp
  have cw : Continuous W := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  have rate : ∀ t ∈ Ioo x b,
      HasDerivAt (fun u => W u*z u) (W t*(f t-k*z t)) t := by
    intro t ht
    convert (dw t).fun_mul (hd t (sub ht)) using 1
    ring
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope
    (fun u => W u * z u) (fun u => W u * (f u-k*z u)) lt
      (cw.continuousOn.fun_mul (hc.mono incl)) rate
  have htz : z t < 0 := by
    by_contra! hn
    exact ht.1.not_ge (last ⟨incl (Ioo_subset_Icc_self ht), hn⟩)
  have hp : 0 ≤ W t*(f t-k*z t) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hf t (sub ht) htz))
  have hn : (W b*z b-W x*z x)/(b-x) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ((mul_neg_of_pos_of_neg (Real.exp_pos _) hneg).trans_le
      (mul_nonneg (Real.exp_pos _).le hx))) (sub_pos.mpr lt)
  exact hp.not_gt (eq.trans_lt hn)

/-- The cooperative system (32)–(33) propagates the signs from the horizon.
Use outward depth, extend q = Q and z = Z continuously to the horizon a,
and bound v-j only from above, permitting divergence towards minus infinity.
The differential equations and horizon limits are hypotheses. -/
theorem vacuum_signs {a b upper : ℝ} {q z v j A d : ℝ → ℝ}
    (hab : a < b) (cq : ContinuousOn q (Icc a b)) (cz : ContinuousOn z (Icc a b))
    (hqa : 1 < q a) (hza : 0 ≤ z a)
    (ck : ContinuousOn (fun t => A t-j t) (Ioc a b))
    (hupper : ∀ t ∈ Ioo a b, v t-j t ≤ upper)
    (signs : ∀ t ∈ Ioo a b, 0 < v t ∧ 0 < j t ∧ 0 < A t ∧ 0 ≤ d t)
    (dq : ∀ t ∈ Ioo a b, HasDerivAt q
      ((A t-j t)*(q t-1) + v t + z t + 2*A t*j t/v t) t)
    (dz : ∀ t ∈ Ioo a b, HasDerivAt z
      ((v t-j t)*z t + 3*d t*(q t+2*j t/v t)) t) :
    1 < q b ∧ 0 ≤ z b := by
  have zpos : ∀ c ∈ Icc a b, (∀ t ∈ Ioo a c, 1 < q t) → 0 ≤ z c := by
    intro c h hc
    have sub : Ioo a c ⊆ Ioo a b := fun _ ht => ⟨ht.1, ht.2.trans_le h.2⟩
    refine nonneg_from_upper_bound (k := upper) h.1
      (cz.mono (Icc_subset_Icc_right h.2)) hza (fun t ht => dz t (sub ht)) ?_
    intro t ht hn
    obtain ⟨hv, hj, _, hd⟩ := signs t (sub ht)
    have hq : 0 < q t := zero_lt_one.trans (hc t ht)
    have hs : 0 ≤ 3*d t*(q t+2*j t/v t) := by positivity
    exact (mul_le_mul_of_nonpos_right (hupper t (sub ht)) hn.le).trans (le_add_of_nonneg_right hs)
  have qpos : ∀ c ∈ Icc a b, 1 < q c := by
    intro c h
    by_contra! hn
    have comp : IsCompact (Icc a b ∩ q ⁻¹' Iic 1) :=
      isCompact_Icc.of_isClosed_subset
        (cq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨x, ⟨⟨hax, hxb⟩, hx⟩, first⟩ := comp.exists_isLeast ⟨c, h, hn⟩
    change q x ≤ 1 at hx
    have lt : a < x := lt_of_le_of_ne hax (by rintro rfl; exact hqa.not_ge hx)
    have before : ∀ t ∈ Ioo a x, 1 < q t := by
      intro t ht
      by_contra! hh
      exact ht.2.not_ge (first ⟨⟨ht.1.le, ht.2.le.trans hxb⟩, hh⟩)
    obtain ⟨l, hal, hlx⟩ := exists_between lt
    have sub : Icc l x ⊆ Ioc a b := fun _ ht => ⟨hal.trans_le ht.1, ht.2.trans hxb⟩
    have sub' : Ioo l x ⊆ Ioo a b := fun _ ht => ⟨hal.trans ht.1, ht.2.trans_le hxb⟩
    apply hx.not_gt
    apply sub_pos.mp
    refine positive_forcing (gap := fun t => q t-1)
      (source := fun t => v t+z t+2*A t*j t/v t)
      hlx ((cq.mono (sub.trans Ioc_subset_Icc_self)).sub continuousOn_const)
      (ck.mono sub) (sub_nonneg.mpr (before l ⟨hal, hlx⟩).le) ?_ ?_
    · intro t ht
      convert (dq t (sub' ht)).sub_const 1 using 1
      ring
    · intro t ht
      obtain ⟨hv, hj, hA, _⟩ := signs t (sub' ht)
      have hz := zpos t (Ioo_subset_Icc_self (sub' ht))
        (fun u hu => before u ⟨hu.1, hu.2.trans ht.2⟩)
      positivity
  exact ⟨qpos b ⟨hab.le, le_rfl⟩, zpos b ⟨hab.le, le_rfl⟩
    (fun t ht => qpos t (Ioo_subset_Icc_self ht))⟩

end StellarReconstruction.Comparison
