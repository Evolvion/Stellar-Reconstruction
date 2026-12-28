import StellarReconstruction.VacuumSlope
import StellarReconstruction.Matching

/-! Section VI A. Near a simple horizon write X = h⁴ F, where F is the
regular, nonzero Frobenius factor. The quantities L = r ∂ᵣ log F and
B = r ∂μ L have finite limits. We derive the singular initial data of
the vacuum sign argument from this local representation. -/

noncomputable section
namespace StellarReconstruction.Horizon

open Filter Topology Set Comparison VacuumSlope

/-- At fixed mass the slope y is the logarithmic derivative in outward
depth. Near the horizon the regular factor contributes just hL. -/
theorem radial {H F : ℝ → ℝ} {r v L : ℝ} (hr : 0 < r)
    (hh : 0 < H r) (hf : F r ≠ 0)
    (dh : HasDerivAt H (v / r) r) (df : HasDerivAt F (L * F r / r) r) :
    HasDerivAt (fun x => Real.log (H x ^ 4 * F x))
      ((4 * v + H r * L) / (r * H r)) r := by
  refine (((dh.fun_pow 4).fun_mul df).log (mul_ne_zero (pow_ne_zero _ hh.ne') hf)).congr_deriv ?_
  norm_num
  field_simp

/-- Coefficient of h in the difference between the scaled mass
derivative of y and y itself. -/
def correction (h L B : ℝ) : ℝ := 4 - 2 * L + h ^ 2 * B

/-- Differentiate the factored branch at fixed r, using the vacuum
metric partials and the mass derivative B/r of its regular remainder. -/
theorem sensitivity {H V A : ℝ → ℝ} {r μ B y Q : ℝ} (hr : 0 < r)
    (hh : 0 < H μ) (hv : 0 < V μ) (hy : 0 < y)
    (dy : y = 4 * V μ + H μ * A μ)
    (dh : HasDerivAt H (-(1 / (r * H μ))) μ)
    (dv : HasDerivAt V ((H μ + V μ) / (r * H μ ^ 2)) μ)
    (da : HasDerivAt A (B / r) μ)
    (dq : HasDerivAt (fun m => Real.log
      (V m ^ 2 * (4 * V m + H m * A m) / (r * H m))) (Q / (r * H μ ^ 2)) μ) :
    Q = 4 + 2 * H μ / V μ + H μ * correction (H μ) (A μ) B / y := by
  have hn : 4 * V μ + H μ * A μ ≠ 0 := dy.symm.trans_ne hy.ne'
  have ht := (dv.const_mul 4).fun_add (dh.fun_mul da)
  have ht' := ((dv.fun_pow 2).fun_mul ht).fun_div (dh.const_mul r) (by positivity)
  have e := (ht'.log (div_ne_zero (mul_ne_zero (pow_ne_zero _ hv.ne') hn)
    (by positivity))).unique dq
  simp only [← dy] at e
  norm_num at e
  unfold correction
  field_simp at e ⊢
  linear_combination -e - V μ * dy

open Matching

/-- The factor data refer to a neighborhood of a single exterior sphere
close to the horizon. F and H are functions of radius at fixed mass.
A is the regular logarithmic derivative L as a function of mass at
fixed radius. The last two conditions define y and Q by differentiation. -/
def Factor (h v d y Q L B : ℝ) : Prop :=
  ∃ (r μ : ℝ) (H F A : ℝ → ℝ), 0 < r ∧ Trial r d (h + v) μ h v ∧
    H r = h ∧ F r ≠ 0 ∧ A μ = L ∧
    HasDerivAt H (v / r) r ∧ HasDerivAt F (L * F r / r) r ∧
    HasDerivAt A (B / r) μ ∧
    HasDerivAt (fun x => Real.log (H x ^ 4 * F x)) (y / (r * h)) r ∧
    HasDerivAt (fun m =>
      let u := vacuumH r d m
      let w := vacuumA r d m - u
      Real.log (w ^ 2 * (4 * w + u * A m) / (r * u))) (Q / (r * h ^ 2)) μ

theorem leading {h v d y Q L B : ℝ} (hf : Factor h v d y Q L B) :
    y = 4 * v + h * L := by
  obtain ⟨r, μ, H, F, A, hr, tr, eh, hf, _, dh, df, _, dy, _⟩ := hf
  have hh := tr.metric
  have hp := radial hr (eh.symm ▸ hh : 0 < H r) hf dh df
  have e := dy.unique hp
  rw [eh] at e
  exact (div_left_inj' (show r * h ≠ 0 by positivity)).mp e

theorem identities {h v d y Q L B : ℝ} (hy : 0 < y)
    (hf : Factor h v d y Q L B) :
    y = 4 * v + h * L ∧ Q = 4 + 2 * h / v + h * correction h L B / y := by
  have ey := leading hf
  obtain ⟨r, μ, H, F, A, hr, tr, _, _, ea, _, _, da, _, dq⟩ := hf
  have hh := tr.metric
  have hv := tr.slope
  refine ⟨ey, ?_⟩
  obtain ⟨eh', du⟩ := metric_partial hr tr
  obtain ⟨eb', db⟩ := geometry_partial hr tr
  let V := fun m => vacuumA r d m - vacuumH r d m
  have ev : V μ = v := by simp [V, eh', eb']
  have dv : HasDerivAt V ((h + v) / (r * h ^ 2)) μ := by
    refine (db.fun_sub du).congr_deriv ?_
    field_simp
    ring
  have hq := sensitivity (H := vacuumH r d) (V := V) (A := A) (B := B) (μ := μ)
    (Q := Q) hr (by rwa [eh']) (by rwa [ev]) hy (by rwa [eh', ev, ea])
    (by rwa [eh']) (by rwa [eh', ev]) da (by rw [eh']; exact dq)
  rwa [eh', ev, ea] at hq

variable {a b lam : ℝ} {h v d y Q m : ℝ → ℝ}

/-- The regular part of the horizon mode has finite first logarithmic
derivative and mixed derivative. The representation is needed only
locally, with no supplied values of Q or Z at the singular endpoint. -/
def Regular (a : ℝ) (h v d y Q : ℝ → ℝ) : Prop :=
  ∃ (L B : ℝ → ℝ) (l β : ℝ),
    Tendsto L (𝓝[>] a) (𝓝 l) ∧ Tendsto B (𝓝[>] a) (𝓝 β) ∧
    ∀ᶠ t in 𝓝[>] a, Factor (h t) (v t) (d t) (y t) (Q t) (L t) (B t)

/-- The lapse equation and h → 0 imply divergence of v even without
a specified limiting mass-to-radius ratio or cosmological parameter. -/
theorem divergence (hh : Tendsto h (𝓝[>] a) (𝓝 0))
    (hv : ∀ᶠ t in 𝓝[>] a, 0 < h t ∧ 0 ≤ d t ∧
      h t ^ 2 = 1 + d t - 2 * m t ∧ h t * v t = m t + d t) :
    Tendsto v (𝓝[>] a) atTop := by
  have hh' : Tendsto h (𝓝[>] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, hv.mono fun _ ht => ht.1⟩
  refine tendsto_atTop_mono' _ ?_
    (hh'.inv_tendsto_nhdsGT_zero.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hv, hh.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with t ht ht'
  obtain ⟨hp, hd, he, hl⟩ := ht
  change (h t)⁻¹ * (1/4) ≤ v t
  rw [inv_mul_le_iff₀ hp]
  nlinarith

/-- The horizon limits in the proof of Lemma 2. In Z the terms of
order v cancel before taking limits. -/
theorem limits (lam : ℝ) (hf : Regular a h v d y Q)
    (hh : Tendsto h (𝓝[>] a) (𝓝 0)) (hv : Tendsto v (𝓝[>] a) atTop)
    (hy : ∀ᶠ t in 𝓝[>] a, 0 < y t) :
    Tendsto (fun t => y t / v t) (𝓝[>] a) (𝓝 4) ∧
    Tendsto Q (𝓝[>] a) (𝓝 4) ∧
    Tendsto (fun t => Z lam (h t) (v t) (y t) (Q t)) (𝓝[>] a) (𝓝 0) := by
  obtain ⟨L, B, l, β, hL, hB, hreg⟩ := hf
  have he := (hy.and hreg).mono fun _ ht => identities ht.1 ht.2
  have hp := hv.eventually (eventually_gt_atTop 0)
  have hc : Tendsto (fun t => correction (h t) (L t) (B t)) (𝓝[>] a)
      (𝓝 (4 - 2 * l + 0 ^ 2 * β)) :=
    (tendsto_const_nhds.sub (hL.const_mul 2)).add ((hh.pow 2).mul hB)
  have hr : Tendsto (fun t => y t / v t) (𝓝[>] a) (𝓝 4) := by
    have hu := ((hh.mul hL).div_atTop hv).const_add 4
    rw [add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hp, he] with t ht ht'
    rw [ht'.1]
    field_simp
  have hyy : Tendsto y (𝓝[>] a) atTop := by
    refine (hv.atTop_mul_pos (by norm_num : (0 : ℝ) < 4) hr).congr' ?_
    filter_upwards [hp] with t ht
    exact mul_div_cancel₀ _ ht.ne'
  refine ⟨hr, ?_, ?_⟩
  · have hu := (((hh.const_mul 2).div_atTop hv).const_add 4).add
      ((hh.mul hc).div_atTop hyy)
    rw [add_zero, add_zero] at hu
    exact hu.congr' (he.mono fun _ ht => ht.2.symm)
  · have hu := (((hh.const_mul 3).sub (hh.mul hL)).add
      ((hh.mul hc).div hr (by norm_num))).add (hyy.const_div_atTop lam)
    simp only [mul_zero, zero_mul, sub_zero, zero_div, add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hp, hy, he] with t ht hyt ht'
    rw [Z, ht'.2, Pi.div_apply]
    field_simp
    linear_combination y t * ht'.1

/-- Assign the limiting value at the singular endpoint. -/
def extend (a c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if x = a then c else f x

theorem extend_eq {x c : ℝ} {f : ℝ → ℝ} (hx : a < x) :
    extend a c f x = f x := ite_eq_right hx.ne'

theorem extend_continuous {f : ℝ → ℝ} {c : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Ioc a b))
    (hl : Tendsto f (𝓝[>] a) (𝓝 c)) : ContinuousOn (extend a c f) (Icc a b) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hlt
  · subst x
    rw [continuousWithinAt_Icc_iff_Ici hab, ← Ioi_insert, continuousWithinAt_insert_self]
    change Tendsto _ _ (𝓝 (extend a c f a))
    rw [show extend a c f a = c from ite_eq_left rfl]
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (extend_eq ht).symm
  · have hs : Ioc a b ∈ 𝓝[Icc a b] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)]
        with z hz hz'
      exact ⟨hz', hz.2⟩
    refine ((hc x ⟨hlt, hx.2⟩).mono_of_mem_nhdsWithin hs).congr_of_eventuallyEq ?_
      (extend_eq hlt)
    filter_upwards [hs] with z hz
    exact extend_eq hz.1

/-- Local data for commuting derivatives of f = log U. At fixed radius,
s varies the mass at speed r h². H, V and W are the vacuum metric,
potential slope and U on that path. The radial partial fᵣ is
(H+V−q)/(r H). Along outward depth the mass partial P = fμ satisfies
P' = (∂ₛ fᵣ)/h by equality of the ordinary mixed partials. -/
def Mixed (r h v y Q : ℝ → ℝ) (lam x : ℝ) : Prop :=
  ∃ (H V W P : ℝ → ℝ) (g : ℝ),
    0 < r x ∧ H 0 = h x ∧ V 0 = v x ∧ W 0 / V 0 ^ 2 = y x ∧
    HasDerivAt H (-(h x)) 0 ∧ HasDerivAt V (h x + v x) 0 ∧
    HasDerivAt W (W 0 * (Q x - 1)) 0 ∧
    HasDerivAt (fun s => (H s + V s - q lam (W s / V s ^ 2)) / (r x * H s)) g 0 ∧
    HasDerivAt r (r x * h x) x ∧ HasDerivAt P (g / h x) x ∧
    Q =ᶠ[𝓝 x] fun t => 1 + r t * h t ^ 2 * P t

/-- Derive the commuted equation of Section VI A at each exterior point. -/
theorem commuted {r : ℝ → ℝ} {x : ℝ} (hh : 0 < h x) (hv : 0 < v x)
    (dh : HasDerivAt h (h x * v x) x)
    (hy : 0 < y x) (hm : Mixed r h v y Q lam x) :
    HasDerivAt Q (commutedRate lam (h x) (v x) (y x) (Q x)) x := by
  obtain ⟨H,V,W,P,g,hr,eh,ev,ey,dH,dV,dW,dg,dr,dP,eq⟩ := hm
  have hw : 0 < W 0 := by
    rw [← ey] at hy
    rw [ev] at hy
    exact (div_pos_iff_of_pos_right (pow_pos hv 2)).mp hy
  have dq := mass_dq (lam := lam) (h := h x) hw (by rwa [ev] : 0 < V 0) dW (by rwa [ev])
  have e := (((dH.fun_add dV).fun_sub dq).fun_div (dH.const_mul (r x))
    (by rw [eh]; positivity)).unique dg
  rw [ey, eh, ev] at e
  have eq' : Q x = 1 + r x * h x ^ 2 * P x := eq.eq_of_nhds
  refine ((((dr.fun_mul (dh.fun_pow 2)).fun_mul dP).const_add 1).congr_deriv
    ?_).congr_of_eventuallyEq eq
  rw [← e, commutedRate, eq']
  norm_num
  field_simp
  ring

variable {ℓ : ℝ}

/-- Lemma 2 from the local regular factor, the vacuum equations and the
local mixed derivative data for log U. Values at the horizon, bounds
on v−j and the slope comparison are all conclusions of the argument. -/
theorem signs {r : ℝ → ℝ} (hab : a < b) (hℓ : 2 ≤ ℓ)
    (hlam : lam = (ℓ - 1) * (ℓ + 2))
    (ch : ContinuousOn h (Ioc a b)) (cv : ContinuousOn v (Ioc a b))
    (cy : ContinuousOn y (Ioc a b)) (cQ : ContinuousOn Q (Ioc a b))
    (cd : ContinuousOn d (Ioc a b))
    (pos : ∀ t ∈ Ioc a b, 0 < h t ∧ 0 < v t ∧ 0 < m t ∧ 0 ≤ d t)
    (metric : ∀ t ∈ Ioo a b, h t ^ 2 = 1 + d t - 2 * m t)
    (lapse : ∀ t ∈ Ioo a b, h t * v t = m t + d t)
    (h0 : Tendsto h (𝓝[>] a) (𝓝 0)) (hf : Regular a h v d y Q)
    (dh : ∀ t ∈ Ioo a b, HasDerivAt h (h t * v t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (3 * d t - (h t + v t) * v t) t)
    (dy : ∀ t ∈ Ioo a b,
      HasDerivAt y (lam + coefficient (h t) (v t) (d t) * y t - y t ^ 2) t)
    (mix : ∀ t ∈ Ioo a b, Mixed r h v y Q lam t) :
    1 < Q b ∧ 0 ≤ Z lam (h b) (v b) (y b) (Q b) ∧ ℓ - 1 ≤ y b := by
  have v0 : Tendsto v (𝓝[>] a) atTop := by
    refine divergence (d := d) (m := m) h0 ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    obtain ⟨hh, _, _, hd⟩ := pos t ⟨ht.1, ht.2.le⟩
    exact ⟨hh, hd, metric t ht, lapse t ht⟩
  have hy : ∀ t ∈ Ioc a b, 0 < y t := by
    have hl : 0 < lam := by rw [hlam]; exact mul_pos (by linarith) (by linarith)
    have hstart : ∀ᶠ t in 𝓝[>] a, 0 < y t := by
      obtain ⟨L, B, l, β, hL, _, hreg⟩ := hf
      have he := h0.mul hL
      rw [zero_mul] at he
      filter_upwards [hreg, he.eventually_const_lt (by norm_num : (-1 : ℝ) < 0),
        v0.eventually (eventually_gt_atTop 1)] with t ht ht' ht''
      rw [leading ht]
      linarith
    have ck : ContinuousOn (fun t => coefficient (h t) (v t) (d t) - y t) (Ioc a b) :=
      (((ch.add cv).const_mul 3).sub ((cd.const_mul 6).div cv
        (fun t ht => (pos t ht).2.1.ne'))).sub cy
    intro x hx
    obtain ⟨u, hu, hu'⟩ := (hstart.and (eventually_mem_set.mpr
      (Ioo_mem_nhdsGT hx.1))).exists
    have sub : Icc u x ⊆ Ioc a b := fun _ hz => ⟨hu'.1.trans_le hz.1, hz.2.trans hx.2⟩
    refine positive_forcing (source := fun _ => lam) hu'.2 (cy.mono sub)
      (ck.mono sub) hu.le ?_ (fun _ _ => hl)
    intro z hz
    refine (dy z ⟨hu'.1.trans hz.1, hz.2.trans_le hx.2⟩).congr_deriv ?_
    ring
  have hpos : ∀ t ∈ Ioc a b, 0 < h t ∧ 0 < v t ∧ 0 < y t ∧ 0 < m t ∧ 0 ≤ d t :=
    fun t ht => ⟨(pos t ht).1, (pos t ht).2.1, hy t ht, (pos t ht).2.2⟩
  obtain ⟨ratio, Q0, S0⟩ := limits lam hf h0 v0 (eventually_of_mem (Ioc_mem_nhdsGT hab) hy)
  have cS : ContinuousOn (fun t => Z lam (h t) (v t) (y t) (Q t)) (Ioc a b) :=
    ((cv.mul cQ).sub (cy.sub (continuousOn_const.div cy (fun t ht => (hy t ht).ne')))).add ch
  rw [← extend_eq (f := Q) (c := 4) hab]
  refine vacuum_lemma hab hℓ hlam ch cv cy (extend_continuous hab cQ Q0)
    (extend_continuous hab cS S0) hpos metric lapse ?_ (ite_eq_left rfl) (ite_eq_left rfl)
    v0 ratio dh dv dy ?_
  · intro t ht
    rw [extend_eq ht.1, extend_eq ht.1]
  · intro t ht
    rw [extend_eq ht.1]
    obtain ⟨hh,hv,_⟩ := pos t ⟨ht.1, ht.2.le⟩
    refine (commuted hh hv (dh t ht) (hy t ⟨ht.1, ht.2.le⟩) (mix t ht)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with u hu
    exact extend_eq hu

end StellarReconstruction.Horizon
