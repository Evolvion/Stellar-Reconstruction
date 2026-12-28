import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Section IV. Factor out a zero at a real sampling node in the disk.
The conjugated Schwarz lemma bounds the quotient even at the removed zero. -/

noncomputable section
namespace StellarReconstruction.DiskFactor

open Metric Set

def mobius (a : ℝ) (z : ℂ) : ℂ := (z - (a : ℂ)) / (1 - (a : ℂ) * z)

theorem norm_gap (a : ℝ) (z : ℂ) :
    ‖1 - (a : ℂ) * z‖ ^ 2 - ‖z - (a : ℂ)‖ ^ 2 = (1 - a ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_lt {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z - (a : ℂ)‖ < ‖1 - (a : ℂ) * z‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_pos, norm_gap]
  have h : |‖z‖| < 1 := by rw [abs_of_nonneg (norm_nonneg _)]; exact mem_ball_zero_iff.mp hz
  exact mul_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr ha))
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr h))

theorem denom_ne {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - (a : ℂ) * z ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (norm_lt ha hz))

theorem maps_disk {a : ℝ} (ha : |a| < 1) : MapsTo (mobius a) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff, mobius, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (denom_ne ha hz))).mpr (norm_lt ha hz)

theorem mobius_diff {a : ℝ} (ha : |a| < 1) : DifferentiableOn ℂ (mobius a) (ball 0 1) := by
  unfold mobius
  exact DifferentiableOn.fun_div (by fun_prop) (by fun_prop) (fun _ hz => denom_ne ha hz)

theorem mobius_inverse {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mobius (-a) (mobius a z) = z := by
  have hn := denom_ne (show |-a| < 1 by rwa [abs_neg]) (maps_disk ha hz)
  rw [mobius, div_eq_iff hn, Complex.ofReal_neg]
  have hd : mobius a z * (1 - (a : ℂ) * z) = z - a := div_mul_cancel₀ _ (denom_ne ha hz)
  linear_combination hd

/-- Removing the Blaschke factor preserves the bound on the entire disk. -/
theorem remove_zero {f : ℂ → ℂ} {a M : ℝ} (ha : 0 ≤ a) (hlt : a < 1)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (hz : f (a : ℂ) = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = ((z - (a : ℂ)) / (1 - (a : ℂ) * z)) * g z := by
  have hp : |a| < 1 := by rwa [abs_of_nonneg ha]
  have hn : |-a| < 1 := by rwa [abs_neg]
  let F := f ∘ mobius (-a)
  have hF : DifferentiableOn ℂ F (ball 0 1) := hf.comp (mobius_diff hn) (maps_disk hn)
  have h0 : F 0 = 0 := by simp [F, mobius, hz]
  have bounded : MapsTo F (ball 0 1) (closedBall (F 0) M) := by
    rw [h0]
    intro z h
    exact mem_closedBall_zero_iff.mpr (hb _ (maps_disk hn h))
  have hd : DifferentiableOn ℂ (dslope F 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr hF
  refine ⟨dslope F 0 ∘ mobius a, hd.comp (mobius_diff hp) (maps_disk hp), ?_, ?_⟩
  · intro z h
    simpa only [Function.comp_apply, div_one] using
      Complex.norm_dslope_le_div_of_mapsTo_ball hF bounded (maps_disk hp h)
  · intro z h
    have H := sub_smul_dslope_of_zero h0 (mobius a z)
    rw [sub_zero, smul_eq_mul, show F (mobius a z) = f z by
      exact congrArg f (mobius_inverse hp h)] at H
    exact H.symm

end StellarReconstruction.DiskFactor
