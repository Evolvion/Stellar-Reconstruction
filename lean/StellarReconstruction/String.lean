import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The string reduction of Sections 2–4. In the outward coordinate s,
D = ρ d/ds and J = D H. The background source is F = E + 3P + 3d.
The auxiliary coefficient U = (dε/dp + 3)(E + P) occurs in both the
source derivative and the tidal equation. No bound on its sign is needed.
-/

noncomputable section
namespace StellarReconstruction.StringModel

open Filter Topology Set

/-- Raw amplitude divided by w = v / ρ. -/
def amplitude (ρ v H : ℝ) : ℝ := H * ρ / v

/-- Continuous flux written using the original perturbation and its slope. -/
def flux (v A F H J : ℝ) : ℝ := v * J - H * (F - 2 * A * v)

/-- Positive Sturm–Liouville pair on a smooth phase. -/
theorem phase_reduction {ρ v A F H J : ℝ → ℝ} {s U lam : ℝ}
    (hρ : 0 < ρ s) (hv : 0 < v s)
    (dρ : HasDerivAt ρ (A s) s)
    (dv : HasDerivAt v ((F s - A s * v s) / ρ s) s)
    (dA : HasDerivAt A ((A s ^ 2 - 1 - 2 * v s ^ 2) / ρ s) s)
    (dF : HasDerivAt F ((2 * (A s - v s) * F s - U * v s) / ρ s) s)
    (dH : HasDerivAt H (J s / ρ s) s)
    (dJ : HasDerivAt J ((-A s * J s -
      (2 * F s + U - 4 * v s ^ 2 - 2 - lam) * H s) / ρ s) s) :
    HasDerivAt (fun u => amplitude (ρ u) (v u) (H u))
      (flux (v s) (A s) (F s) (H s) (J s) / v s ^ 2) s ∧
    HasDerivAt (fun u => flux (v u) (A u) (F u) (H u) (J u))
      (lam * (v s / ρ s) ^ 2 * amplitude (ρ s) (v s) (H s)) s := by
  unfold amplitude flux
  constructor
  · convert (dH.fun_mul dρ).fun_div dv hv.ne' using 1
    field_simp
    ring
  · convert (dv.fun_mul dJ).sub (dH.fun_mul (dF.fun_sub ((dA.const_mul 2).fun_mul dv))) using 1
    field_simp
    ring

/-- At an equilibrium interface the outer minus inner increments satisfy
ΔF = ΔE and ΔJ = H ΔE / v. Both one-sided values of H, ρ, A, v agree.
The cancellation works for either sign of ΔE and at nonzero pressure. -/
theorem interface_flux {v A F₁ F₂ H J₁ J₂ ΔE : ℝ} (hv : 0 < v)
    (hF : F₂ - F₁ = ΔE) (hJ : J₂ - J₁ = H * ΔE / v) :
    flux v A F₂ H J₂ = flux v A F₁ H J₁ := by
  rw [sub_eq_iff_eq_add.mp hF, sub_eq_iff_eq_add.mp hJ]
  unfold flux
  field_simp
  ring

/-- A continuous local inverse of the inward string coordinate has
ds/dξ = -v² because dξ/ds = -1/v². -/
theorem inverse_coordinate {s ξ : ℝ → ℝ} {x v : ℝ} (hv : 0 < v)
    (hc : ContinuousAt s x) (hi : ∀ᶠ u in 𝓝 x, ξ (s u) = u)
    (hd : HasDerivAt ξ (-1 / v ^ 2) (s x)) :
    HasDerivAt s (-(v ^ 2)) x := by
  have hn : (-1 : ℝ) / v ^ 2 ≠ 0 := by positivity
  convert HasDerivAt.of_local_left_inverse hc hd hn hi using 1
  field_simp

/-- The two first-order identities in the inward string coordinate.
Here s(ξ) is the inverse radial chart. -/
theorem inward_system {X P s : ℝ → ℝ} {x ρ v lam : ℝ}
    (hv : 0 < v)
    (ds : HasDerivAt s (-(v ^ 2)) x)
    (dX : HasDerivAt X (P (s x) / v ^ 2) (s x))
    (dP : HasDerivAt P (lam * (v / ρ) ^ 2 * X (s x)) (s x)) :
    HasDerivAt (X ∘ s) (-P (s x)) x ∧
    HasDerivAt (fun u => -P (s u)) (lam * (v ^ 4 / ρ ^ 2) * X (s x)) x := by
  constructor
  · convert dX.comp x ds using 1
    field_simp
  · convert (dP.comp x ds).fun_neg using 1
    · rfl
    rw [div_pow]
    ring

/-- If the radial system holds near an inward point, the transformed
amplitude has actual second derivative λ f X with f = v⁴ / ρ².
The direction of ξ gives the minus sign in the boundary response. -/
theorem krein_string {X P s ρ v : ℝ → ℝ} {x lam : ℝ}
    (sys : ∀ᶠ u in 𝓝 x,
      0 < ρ (s u) ∧ 0 < v (s u) ∧
      HasDerivAt s (-(v (s u) ^ 2)) u ∧
      HasDerivAt X (P (s u) / v (s u) ^ 2) (s u) ∧
      HasDerivAt P (lam * (v (s u) / ρ (s u)) ^ 2 * X (s u)) (s u)) :
    0 < v (s x) ^ 4 / ρ (s x) ^ 2 ∧
    HasDerivAt (X ∘ s) (-P (s x)) x ∧
    HasDerivAt (deriv (X ∘ s)) (lam * (v (s x) ^ 4 / ρ (s x) ^ 2) * X (s x)) x ∧
    -deriv (X ∘ s) x / X (s x) = (ρ (s x) * P (s x) / X (s x)) / ρ (s x) := by
  obtain ⟨hr, hv, ds, dX, dP⟩ := sys.self_of_nhds
  obtain ⟨h₁,h₂⟩ := inward_system hv ds dX dP
  refine ⟨by positivity, h₁, h₂.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [sys] with u hu
    obtain ⟨_, hv', hs', hx', hp'⟩ := hu
    exact (inward_system hv' hs' hx' hp').1.deriv
  · rw [h₁.deriv, neg_neg, div_right_comm, mul_div_cancel_left₀ _ hr.ne']

/-- The nonnegative derivative of X Π propagates both positive initial
values across a compact radial interval where the first-order system holds. -/
theorem propagate_positive {X P v ρ : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b)
    (hlam : 0 ≤ lam) (hXa : 0 < X a) (hPa : 0 < P a)
    (hcX : ContinuousOn X (Icc a b)) (hcP : ContinuousOn P (Icc a b))
    (dX : ∀ s ∈ Ioo a b, HasDerivAt X (P s / v s ^ 2) s)
    (dP : ∀ s ∈ Ioo a b, HasDerivAt P (lam * (v s / ρ s) ^ 2 * X s) s) :
    0 < X b ∧ 0 < P b := by
  have hm : MonotoneOn (fun s => X s * P s) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => P s ^ 2 / v s ^ 2 + lam * (v s / ρ s) ^ 2 * X s ^ 2)
      (convex_Icc a b) (hcX.fun_mul hcP) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hd := (dX s hs).fun_mul (dP s hs)
      apply HasDerivAt.hasDerivWithinAt
      convert hd using 1
      ring
    · intros
      positivity
  have pos : ∀ z ∈ Icc a b, 0 < X z * P z := fun z hz =>
    (mul_pos hXa hPa).trans_le (hm (left_mem_Icc.mpr hab) hz hz.1)
  have hXb : 0 < X b := by
    by_contra! h
    obtain ⟨z,hz,h0⟩ := intermediate_value_Icc' hab hcX (show 0 ∈ Icc (X b) (X a) from ⟨h,hXa.le⟩)
    have hpos := pos z hz
    rw [h0,zero_mul] at hpos
    exact lt_irrefl _ hpos
  exact ⟨hXb, pos_of_mul_pos_right (pos b (right_mem_Icc.mpr hab)) hXb.le⟩

/-- Direct reduction on a smooth phase, starting from the background and
metric equations in s. The inward chart is a continuous local inverse of ξ,
with its differential prescribed in the outward coordinate. -/
theorem phase_to_string {ρ v A F H J U s ξ : ℝ → ℝ} {x lam : ℝ}
    (hi : ∀ᶠ u in 𝓝 x, ξ (s u) = u)
    (chart : ∀ᶠ u in 𝓝 x,
      ContinuousAt s u ∧ HasDerivAt ξ (-1 / v (s u) ^ 2) (s u))
    (phase : ∀ᶠ t in 𝓝 (s x),
      0 < ρ t ∧ 0 < v t ∧
      HasDerivAt ρ (A t) t ∧
      HasDerivAt v ((F t - A t * v t) / ρ t) t ∧
      HasDerivAt A ((A t ^ 2 - 1 - 2 * v t ^ 2) / ρ t) t ∧
      HasDerivAt F ((2 * (A t - v t) * F t - U t * v t) / ρ t) t ∧
      HasDerivAt H (J t / ρ t) t ∧
      HasDerivAt J ((-A t * J t -
        (2 * F t + U t - 4 * v t ^ 2 - 2 - lam) * H t) / ρ t) t) :
    let X := fun t => amplitude (ρ t) (v t) (H t)
    let P := fun t => flux (v t) (A t) (F t) (H t) (J t)
    let f := fun u => v (s u) ^ 4 / ρ (s u) ^ 2
    0 < f x ∧
    HasDerivAt (X ∘ s) (-P (s x)) x ∧
    HasDerivAt (deriv (X ∘ s)) (lam * f x * X (s x)) x ∧
    -deriv (X ∘ s) x / X (s x) = (ρ (s x) * P (s x) / X (s x)) / ρ (s x) := by
  intro X P f
  apply krein_string (X := X) (P := P) (v := v) (ρ := ρ)
  have hc : ContinuousAt s x := chart.self_of_nhds.1
  filter_upwards [chart, hi.eventually_nhds, hc.tendsto.eventually phase]
    with u hu heu hsu
  obtain ⟨hr, hv, dρ, dv, dA, dF, dH, dJ⟩ := hsu
  exact ⟨hr, hv, inverse_coordinate hv hu.1 heu hu.2,
    phase_reduction hr hv dρ dv dA dF dH dJ⟩

/-- AdS boundary data transfer by a matrix with rows (a,b), (c,d).
The assumptions are the transfer of both components and the definition
of the asymptotic datum. -/
theorem ads_transfer {a b c d Xb Pb Xinf Pinf L u : ℝ}
    (hX : 0 < Xinf) (hL : 0 < L) (hb : 0 < Xb)
    (hu : u = L * Pinf / Xinf)
    (hrow₁ : Xb = a * Xinf + b * Pinf) (hrow₂ : Pb = c * Xinf + d * Pinf) :
    0 < a + b * (u / L) ∧ Pb / Xb = (c + d * (u / L)) / (a + b * (u / L)) := by
  have hx : a + b * (u / L) = Xb / Xinf := by
    rw [hu, hrow₁]
    field_simp
  have hp : c + d * (u / L) = Pb / Xinf := by
    rw [hu, hrow₂]
    field_simp
  rw [hx, hp]
  exact ⟨div_pos hb hX, by field_simp⟩

/-- Two solutions with common coefficients have constant Wronskian.
This also gives determinant preservation for the two columns of the
exterior transfer matrix. -/
theorem wronskian_invariant {v ρ X P Y Q : ℝ → ℝ} {a b lam : ℝ}
    (hab : a ≤ b)
    (hX : ContinuousOn X (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hY : ContinuousOn Y (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (dX : ∀ s ∈ Ioo a b, HasDerivAt X (P s / v s ^ 2) s)
    (dP : ∀ s ∈ Ioo a b, HasDerivAt P (lam * (v s / ρ s) ^ 2 * X s) s)
    (dY : ∀ s ∈ Ioo a b, HasDerivAt Y (Q s / v s ^ 2) s)
    (dQ : ∀ s ∈ Ioo a b, HasDerivAt Q (lam * (v s / ρ s) ^ 2 * Y s) s) :
    P b * Y b - Q b * X b = P a * Y a - Q a * X a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  let W := fun s => P s * Y s - Q s * X s
  have hc : ContinuousOn W (Icc a b) := (hP.fun_mul hY).sub (hQ.fun_mul hX)
  have hd : ∀ s ∈ Ioo a b, HasDerivAt W 0 s := by
    intro s hs
    unfold W
    convert ((dP s hs).fun_mul (dY s hs)).fun_sub
      ((dQ s hs).fun_mul (dX s hs)) using 1
    ring
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hlt hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

end StellarReconstruction.StringModel
