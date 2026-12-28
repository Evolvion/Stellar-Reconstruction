import StellarReconstruction.Inverse

/-! Quadratic forms for real interpolation data on a finite set of frequencies. -/

noncomputable section
namespace StellarReconstruction.Pick

def PositiveOn (s : Finset ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ c : ℝ → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * K i j

def node (t : ℝ) : ℝ := (t - 1) / (t + 1)

def value (ψ : ℝ → ℝ) (t : ℝ) : ℝ := (ψ (t ^ 2) - t) / (ψ (t ^ 2) + t)

def kernel (w : ℝ → ℝ) (i j : ℝ) : ℝ :=
  (1 - w i * w j) / (1 - node i * node j)

def reduced (w : ℝ → ℝ) (a i : ℝ) : ℝ :=
  ((w i - w a) / (1 - w a * w i)) / ((node i - node a) / (1 - node a * node i))

theorem node_abs {i : ℝ} (hi : 0 < i) : |node i| < 1 := by
  rw [node, abs_lt]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem node_ne {i j : ℝ} (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j) : node i ≠ node j := by
  rw [node, node, ne_eq, div_eq_div_iff (by positivity) (by positivity)]
  intro h
  exact hne (by nlinarith)

end StellarReconstruction.Pick
