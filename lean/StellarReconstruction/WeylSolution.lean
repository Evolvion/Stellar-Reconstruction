import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Section IV. The decaying branch of the string equation fixes the response.
All derivatives are taken in the inward string coordinate. -/

noncomputable section
namespace StellarReconstruction.WeylSolution

open Set Filter Topology

/-- A positive, decaying solution of (21) with derivative P. At zero we
only require continuous traces of Y and P. -/
structure Decaying (f : ℝ → ℝ) (k : ℝ) (Y P : ℝ → ℝ) : Prop where
  contY : ContinuousOn Y (Ici 0)
  contP : ContinuousOn P (Ici 0)
  dY : ∀ x, 0 < x → HasDerivAt Y (P x) x
  dP : ∀ x, 0 < x → HasDerivAt P (k * f x * Y x) x
  pos : ∀ x, 0 ≤ x → 0 < Y x
  decay : Tendsto Y atTop (𝓝 0)

variable {f : ℝ → ℝ} {k : ℝ} {Y P Z Q : ℝ → ℝ}

theorem derivative_monotone (hf : ∀ x, 0 ≤ x → 0 < f x) (hk : 0 < k)
    (hy : Decaying f k Y P) : MonotoneOn P (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => k * f x * Y x)
    (convex_Ici 0) hy.contP ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hy.dP x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    exact (mul_pos (mul_pos hk (hf x hx.le)) (hy.pos x hx.le)).le

/-- A nonnegative derivative at any point would force Y to be nondecreasing
from that point onwards, contradicting positivity and decay. -/
theorem derivative_neg (hf : ∀ x, 0 ≤ x → 0 < f x) (hk : 0 < k)
    (hy : Decaying f k Y P) {x : ℝ} (hx : 0 ≤ x) : P x < 0 := by
  by_contra! h
  have inc : MonotoneOn Y (Ici x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := P)
      (convex_Ici x) (hy.contY.mono (Ici_subset_Ici.mpr hx)) ?_ ?_
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      exact (hy.dY z (hx.trans_lt hz)).hasDerivWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      exact h.trans (derivative_monotone hf hk hy hx (hx.trans hz.le) hz.le)
  obtain ⟨z, hz, hl⟩ := ((eventually_ge_atTop x).and
    (hy.decay.eventually (gt_mem_nhds (hy.pos x hx)))).exists
  exact (not_lt.mpr (inc (mem_Ici.mpr le_rfl) hz hz)) hl

/-- No asymptotic estimate for the derivatives is needed. -/
theorem cross_term_decay (hf : ∀ x, 0 ≤ x → 0 < f x) (hk : 0 < k)
    (hy : Decaying f k Y P) (hz : Decaying f k Z Q) :
    Tendsto (fun x => P x * Z x) atTop (𝓝 0) := by
  have lo : Tendsto (fun x => P 0 * Z x) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.decay.const_mul (P 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right
      (derivative_monotone hf hk hy (mem_Ici.mpr le_rfl) hx hx) (hz.pos x hx).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonpos_of_nonpos_of_nonneg (derivative_neg hf hk hy hx).le (hz.pos x hx).le

theorem wronskian (hy : Decaying f k Y P) (hz : Decaying f k Z Q)
    {x : ℝ} (hx : 0 < x) : P x * Z x - Q x * Y x = P 0 * Z 0 - Q 0 * Y 0 := by
  let W := fun s => P s * Z s - Q s * Y s
  have hc : ContinuousOn W (Icc 0 x) :=
    ((hy.contP.fun_mul hz.contY).sub (hz.contP.fun_mul hy.contY)).mono Icc_subset_Ici_self
  have hd : ∀ s ∈ Ioo 0 x, HasDerivAt W 0 s := by
    intro s hs
    unfold W
    convert ((hy.dP s hs.1).fun_mul (hz.dY s hs.1)).fun_sub
      ((hz.dP s hs.1).fun_mul (hy.dY s hs.1)) using 1
    ring
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hx hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hx.ne'))

/-- The measured logarithmic slope is independent of the normalization
and choice of positive decaying solution. -/
theorem slope_unique (hf : ∀ x, 0 ≤ x → 0 < f x) (hk : 0 < k)
    (hy : Decaying f k Y P) (hz : Decaying f k Z Q) : -P 0 / Y 0 = -Q 0 / Z 0 := by
  have ht := (cross_term_decay hf hk hy hz).sub (cross_term_decay hf hk hz hy)
  have hc : Tendsto (fun _ : ℝ => P 0 * Z 0 - Q 0 * Y 0) atTop (𝓝 (0 - 0)) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact wronskian hy hz hx
  have he : P 0 * Z 0 - Q 0 * Y 0 = 0 := by
    simpa only [sub_zero] using tendsto_nhds_unique tendsto_const_nhds hc
  rw [div_eq_div_iff (hy.pos 0 le_rfl).ne' (hz.pos 0 le_rfl).ne', neg_mul, neg_mul,
    sub_eq_zero.mp he]

end StellarReconstruction.WeylSolution
