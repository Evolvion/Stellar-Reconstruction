import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Geometry in the inward depth coordinate

Paper 5, Sections 2 and 5. The variable t increases inward. At a given
depth write z = m/r, d = a r², E = 4πr²ε and P = 4πr²p. The stellar
equations in this coordinate are the inputs. The change to B = 1/ρ
and its linear differential equation are conclusions.
-/

namespace StellarReconstruction.Geometry

open Filter Topology

/-- Equation (8) from the radial metric and lapse slope. -/
theorem constraint {h v A z P d : ℝ}
    (hh : h ^ 2 = 1 - 2 * z + d) (hv : h * v = z + P + d) (hA : A = h + v) :
    A ^ 2 - 1 = v ^ 2 + 2 * P + 3 * d := by
  rw [hA]
  linear_combination hh + 2 * hv

/-- At an interior point of a smooth phase the energy density cancels
    in the rate of A = h + v. The sign is for inward depth. -/
theorem inward_gradient {h v : ℝ → ℝ} {t z E P d : ℝ}
    (hh : h t ^ 2 = 1 - 2 * z + d) (hv : h t * v t = z + P + d)
    (dh : HasDerivAt h (E + P - h t * v t) t)
    (dv : HasDerivAt v ((h t + v t) * v t - E - 3 * P - 3 * d) t) :
    HasDerivAt (fun u => h u + v u) (1 - (h t + v t) ^ 2 + 2 * v t ^ 2) t := by
  refine (dh.add dv).congr_deriv ?_
  linear_combination constraint hh hv rfl

/-- Equation (25) for ρ = rN, using the two radial rates. -/
theorem inward_radius {r N : ℝ → ℝ} {t h v : ℝ}
    (dr : HasDerivAt r (-(r t) * h) t) (dN : HasDerivAt N (-v * N t) t) :
    HasDerivAt (fun u => r u * N u) (-(h + v) * (r t * N t)) t := by
  refine (dr.mul dN).congr_deriv ?_
  ring

/-- The first derivative of the reciprocal area radius. -/
theorem reciprocal_rate {ρ : ℝ → ℝ} {t a : ℝ}
    (hρ : HasDerivAt ρ (-a * ρ t) t) (hpos : 0 < ρ t) :
    HasDerivAt (fun u => 1 / ρ u) (a * (1 / ρ t)) t := by
  refine ((hasDerivAt_const t (1 : ℝ)).fun_div hρ hpos.ne').congr_deriv ?_
  field_simp
  ring

/-- The two first-order equations for B and its derivative (equation (4)).
    No derivative or continuity of the input b is needed for this pointwise step. -/
theorem linearize {A ρ : ℝ → ℝ} {t v b : ℝ}
    (hρ : HasDerivAt ρ (-(A t) * ρ t) t)
    (hA : HasDerivAt A (1 - A t ^ 2 + 2 * v ^ 2) t)
    (hpos : 0 < ρ t) (hb : b = v ^ 2 / ρ t) :
    HasDerivAt (fun u => 1 / ρ u) (A t * (1 / ρ t)) t ∧
    HasDerivAt (fun u => A u * (1 / ρ u)) (1 / ρ t + 2 * b) t := by
  have dB := reciprocal_rate hρ hpos
  refine ⟨dB, (hA.mul dB).congr_deriv ?_⟩
  rw [hb]
  ring

/-- In a neighborhood where the radial rate equation holds, the actual
    derivative of B = 1/ρ has derivative B + 2b at t. -/
theorem reciprocal_second_derivative {A ρ : ℝ → ℝ} {t v b : ℝ}
    (hρ : ∀ᶠ u in 𝓝 t, HasDerivAt ρ (-(A u) * ρ u) u)
    (hA : HasDerivAt A (1 - A t ^ 2 + 2 * v ^ 2) t)
    (hpos : 0 < ρ t) (hb : b = v ^ 2 / ρ t) :
    HasDerivAt (deriv (fun u => 1 / ρ u)) (1 / ρ t + 2 * b) t := by
  have dρ := hρ.self_of_nhds
  refine (linearize dρ hA hpos hb).2.congr_of_eventuallyEq ?_
  have pos : ∀ᶠ u in 𝓝 t, 0 < ρ u := dρ.continuousAt.eventually (lt_mem_nhds hpos)
  exact (hρ.and pos).mono fun _ hu => (reciprocal_rate hu.1 hu.2).deriv

/-- In the depth coordinate, the positive square root of the string density
    in (20) gives exactly the forcing coefficient in (25). -/
theorem string_forcing {ρ v : ℝ} (hρ : 0 < ρ) :
    Real.sqrt (v ^ 4 / ρ ^ 2) = v ^ 2 / ρ := by
  have heq : v ^ 4 / ρ ^ 2 = (v ^ 2 / ρ) ^ 2 := by rw [div_pow]; ring
  rw [heq, Real.sqrt_sq (div_nonneg (sq_nonneg v) hρ.le)]

/-- Substituting the four smooth-phase rates all the way into (4).
    Here f is evaluated at the string coordinate corresponding to t. -/
theorem smooth_phase_linearization {r N h v : ℝ → ℝ} {t z E P d f : ℝ}
    (hr : 0 < r t) (hN : 0 < N t)
    (hh : h t ^ 2 = 1 - 2 * z + d) (hv : h t * v t = z + P + d)
    (dr : HasDerivAt r (-(r t) * h t) t) (dN : HasDerivAt N (-(v t) * N t) t)
    (dh : HasDerivAt h (E + P - h t * v t) t)
    (dv : HasDerivAt v ((h t + v t) * v t - E - 3 * P - 3 * d) t)
    (hf : f = v t ^ 4 / (r t * N t) ^ 2) :
    HasDerivAt (fun u => 1 / (r u * N u)) ((h t + v t) * (1 / (r t * N t))) t ∧
    HasDerivAt (fun u => (h u + v u) * (1 / (r u * N u)))
      (1 / (r t * N t) + 2 * Real.sqrt f) t := by
  exact linearize (A := fun u => h u + v u) (ρ := fun u => r u * N u)
    (inward_radius dr dN) (inward_gradient hh hv dh dv) (mul_pos hr hN)
    (hf ▸ string_forcing (mul_pos hr hN))

/-- Inverting the depth rates is unambiguous on the nonnegative branch of v. -/
theorem recover_rates {A B D b v h : ℝ}
    (hB : 0 < B) (hv : 0 ≤ v) (hD : D = A * B) (hb : b = v ^ 2 * B)
    (hA : A = h + v) :
    A = D / B ∧ v = Real.sqrt (b / B) ∧ h = D / B - Real.sqrt (b / B) := by
  have h₁ : A = D / B := (eq_div_iff hB.ne').mpr hD.symm
  have h₂ : v = Real.sqrt (b / B) := by
    rw [hb, mul_div_cancel_right₀ _ hB.ne', Real.sqrt_sq hv]
  exact ⟨h₁, h₂, by rw [← h₁, ← h₂, hA, add_sub_cancel_right]⟩

/-- The lapse, enclosed mass and scaled pressure in (27)–(28). -/
theorem recover_background {r N B m P a h v A : ℝ}
    (hr : 0 < r) (hN : 0 < N) (hB : B = 1 / (r * N))
    (hh : h ^ 2 = 1 - 2 * (m / r) + a * r ^ 2)
    (hv : h * v = m / r + P + a * r ^ 2) (hA : A = h + v) :
    N = 1 / (r * B) ∧ m = r / 2 * (1 + a * r ^ 2 - h ^ 2) ∧
    P = (A ^ 2 - v ^ 2 - 1 - 3 * a * r ^ 2) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]
    field_simp
  · rw [hh]
    field_simp
    ring
  · linear_combination - (constraint hh hv hA) / 2

/-- Read the physical pressure at a positive radius from the scaled constraint. -/
theorem recover_pressure {r p A v a : ℝ} (hr : 0 < r)
    (hP : 4 * Real.pi * r ^ 2 * p = (A ^ 2 - v ^ 2 - 1 - 3 * a * r ^ 2) / 2) :
    p = (A ^ 2 - v ^ 2 - 1 - 3 * a * r ^ 2) / (8 * Real.pi * r ^ 2) := by
  have hp := Real.pi_pos
  field_simp
  linear_combination 2 * hP

/-- Read the density at an ordinary differentiability point in areal radius.
    The value at an interface itself is intentionally left unspecified. -/
theorem recover_density {m : ℝ → ℝ} {r ε : ℝ} (hr : 0 < r)
    (hm : HasDerivAt m (4 * Real.pi * r ^ 2 * ε) r) :
    ε = deriv m r / (4 * Real.pi * r ^ 2) := by
  have hp := Real.pi_pos
  rw [hm.deriv]
  field_simp

/-- One-sided derivative of b = v²B. This form stays polynomial in the rates. -/
theorem coefficient_side {B v : ℝ → ℝ} {t A E P d : ℝ} {S : Set ℝ}
    (dB : HasDerivWithinAt B (A * B t) S t)
    (dv : HasDerivWithinAt v (A * v t - E - 3 * P - 3 * d) S t) :
    HasDerivWithinAt (fun u => v u ^ 2 * B u)
      ((3 * A * v t - 2 * (E + 3 * P + 3 * d)) * v t * B t) S t := by
  refine ((dv.fun_pow 2).mul dB).congr_deriv ?_
  push_cast
  ring

/-- Equation (29). Outer minus inner means the left derivative minus the right
    derivative in inward depth. Only the energy density differs in the two rates. -/
theorem coefficient_jump {B v : ℝ → ℝ} {t A P d r εout εin : ℝ}
    (dB : HasDerivAt B (A * B t) t)
    (dout : HasDerivWithinAt v
      (A * v t - 4 * Real.pi * r ^ 2 * εout - 3 * P - 3 * d) (Set.Iic t) t)
    (din : HasDerivWithinAt v
      (A * v t - 4 * Real.pi * r ^ 2 * εin - 3 * P - 3 * d) (Set.Ici t) t) :
    derivWithin (fun u => v u ^ 2 * B u) (Set.Iic t) t -
      derivWithin (fun u => v u ^ 2 * B u) (Set.Ici t) t =
      -8 * Real.pi * r ^ 2 * v t * B t * (εout - εin) := by
  rw [(coefficient_side dB.hasDerivWithinAt dout).derivWithin (uniqueDiffWithinAt_Iic t),
      (coefficient_side dB.hasDerivWithinAt din).derivWithin (uniqueDiffWithinAt_Ici t)]
  ring

end StellarReconstruction.Geometry
