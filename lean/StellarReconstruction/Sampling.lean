import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 4. The arithmetic part of the zero-set argument for the
Cayley transform. No spectral representation is postulated here. -/

noncomputable section
namespace StellarReconstruction.Sampling

def frequency (l : ℕ) : ℝ := Real.sqrt (((l : ℝ) - 1) * (l + 2))
def node (l : ℕ) : ℝ := (frequency l - 1) / (frequency l + 1)

theorem frequency_bounds {l : ℕ} (hl : 2 ≤ l) :
    1 ≤ frequency l ∧ frequency l ≤ (l : ℝ) + 1 := by
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith

theorem node_bounds {l : ℕ} (hl : 2 ≤ l) :
    0 ≤ node l ∧ node l < 1 ∧ 1 / (l : ℝ) ≤ 1 - |node l| := by
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨hlow, hhigh⟩ := frequency_bounds hl
  have hp : 0 < frequency l + 1 := by linarith
  have hlo : 0 < (l : ℝ) := by linarith
  have nn : 0 ≤ node l := div_nonneg (sub_nonneg.mpr hlow) hp.le
  refine ⟨nn, (div_lt_iff₀ hp).mpr (by linarith), ?_⟩
  rw [abs_of_nonneg nn, node]
  field_simp
  linarith

theorem node_strict {l k : ℕ} (hl : 2 ≤ l) (hlt : l < k) : node l < node k := by
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h' : (l : ℝ) < k := by exact_mod_cast hlt
  have hf : frequency l < frequency k := by
    apply Real.sqrt_lt_sqrt
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith [mul_pos (sub_pos.mpr h') (show 0 < (k : ℝ) + l + 1 by linarith)]
  have lo := (frequency_bounds hl).1
  unfold node
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For an injective list of degrees, this is the failure of the Blaschke
condition on the corresponding distinct points of the unit disk. -/
theorem disk_divergence {ι : Type*} (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i)
    (diverges : ¬ Summable (fun i => 1 / (l i : ℝ))) :
    ¬ Summable (fun i => 1 - |node (l i)|) := by
  intro h
  exact diverges (Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun i => (node_bounds (hl i)).2.2) h)

/-- The concrete sequence 2, 4, 6, ... satisfies the required divergence. -/
theorem even_divergence :
    ¬ Summable (fun n : ℕ => 1 - |node (2 * (n + 1))|) := by
  apply disk_divergence (fun n : ℕ => 2 * (n + 1)) (by intro n; omega)
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine (h.mul_left (2 : ℝ)).congr ?_
  intro n
  push_cast
  field_simp

end StellarReconstruction.Sampling
