import StellarReconstruction.Blaschke
import StellarReconstruction.Bernstein

/-! Discrete determination of a complete Bernstein response on (0,∞).
The finite-measure form includes the affine part via endpoint atoms. -/

noncomputable section
namespace StellarReconstruction.Spectral

open Sampling Bernstein MeasureTheory Set

def eigenvalue (l : ℕ) : ℝ := ((l : ℝ) - 1) * (l + 2)

theorem frequency_squared {l : ℕ} (hl : 2 ≤ l) : frequency l ^ 2 = eigenvalue l := by
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  exact Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))

theorem eigenvalue_pos {l : ℕ} (hl : 2 ≤ l) : 0 < eigenvalue l := by
  rw [← frequency_squared hl]
  exact pow_pos (lt_of_lt_of_le zero_lt_one (frequency_bounds hl).1) _

/-- This hypothesis contains precisely the positive measure representation. -/
def Represented (ψ : ℝ → ℝ) : Prop :=
  ∃ μ : Measure Parameter, IsFiniteMeasure μ ∧ EqOn ψ (response μ) (Ioi 0)

variable {ι : Type*} {ψ φ : ℝ → ℝ}

/-- Discrete samples suffice for any two represented responses, independently
of how those responses were obtained. -/
theorem determine (hψ : Represented ψ) (hφ : Represented φ)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |node (l i)|))
    (hs : ∀ i, ψ (eigenvalue (l i)) = φ (eigenvalue (l i))) : EqOn ψ φ (Ioi 0) := by
  obtain ⟨μ, hμ, h1⟩ := hψ
  obtain ⟨ν, hν, h2⟩ := hφ
  have sample : ∀ i, weyl μ (Complex.I * ↑(frequency (l i))) =
      weyl ν (Complex.I * ↑(frequency (l i))) := by
    intro i
    have ht := lt_of_lt_of_le zero_lt_one (frequency_bounds (hl i)).1
    have hp : eigenvalue (l i) ∈ Ioi (0 : ℝ) := eigenvalue_pos (hl i)
    rw [imaginary μ ht, imaginary ν ht, frequency_squared (hl i), ← h1 hp, ← h2 hp, hs i]
  intro x hx
  have ht := Real.sqrt_pos.mpr (mem_Ioi.mp hx)
  have he := Blaschke.imaginary_unique (herglotz μ) (herglotz ν) l hl hinj hd sample ht
  rw [imaginary μ ht, imaginary ν ht, Real.sq_sqrt (mem_Ioi.mp hx).le, ← h1 hx, ← h2 hx] at he
  exact Complex.ofReal_injective
    (mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')) he)

theorem determine_multipoles (hψ : Represented ψ) (hφ : Represented φ)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ)))
    (hs : ∀ i, ψ (eigenvalue (l i)) = φ (eigenvalue (l i))) : EqOn ψ φ (Ioi 0) :=
  determine hψ hφ l hl hinj (disk_divergence l hl hd) hs

theorem determine_even (hψ : Represented ψ) (hφ : Represented φ)
    (hs : ∀ n : ℕ, ψ (eigenvalue (2 * (n + 1))) = φ (eigenvalue (2 * (n + 1)))) :
    EqOn ψ φ (Ioi 0) :=
  determine hψ hφ (fun n => 2 * (n + 1)) (by intro n; omega)
    (by intro i j h; dsimp at h; omega) even_divergence hs

end StellarReconstruction.Spectral
