import StellarReconstruction.Sampling
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! Section IV. The two Cayley maps turn a Herglotz function on the upper
half-plane into a bounded holomorphic function on the unit disk. The
positive imaginary axis becomes the real diameter of the disk. -/

noncomputable section
namespace StellarReconstruction.Cayley

open Complex Metric

/-- Analytic and sign properties required of the canonical Weyl function. -/
structure Herglotz (W : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ W {z : ℂ | 0 < z.im}
  pos : ∀ z : ℂ, 0 < z.im → 0 ≤ (W z).im

def upper (z : ℂ) : ℂ := I * (1 + z) / (1 - z)
def disk (W : ℂ → ℂ) (z : ℂ) : ℂ := (W (upper z) - I) / (W (upper z) + I)

theorem upper_denom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he, mem_ball, dist_zero_right, norm_one] at hz
  exact lt_irrefl _ hz

theorem upper_im {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (upper z).im := by
  have hn : normSq z < 1 := by
    rw [← not_le, one_le_normSq_iff]
    simpa [mem_ball] using hz
  rw [upper, div_im, I_mul_im, I_mul_re, ← sub_div]
  apply div_pos _ (normSq_pos.mpr (upper_denom hz))
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]
  rw [normSq_apply] at hn
  nlinarith

theorem disk_denom {w : ℂ} (hw : 0 ≤ w.im) : w + I ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  rw [add_im, I_im, zero_im] at hi
  linarith

variable {W V : ℂ → ℂ}

theorem disk_diff (h : Herglotz W) : DifferentiableOn ℂ (disk W) (ball 0 1) := by
  have hc : DifferentiableOn ℂ upper (ball 0 1) :=
    ((differentiableOn_const I).mul ((differentiableOn_const 1).add differentiableOn_id)).div
      ((differentiableOn_const 1).sub differentiableOn_id) (fun _ hz => upper_denom hz)
  have hw := h.diff.comp hc (fun _ hz => upper_im hz)
  exact (hw.sub (differentiableOn_const I)).div (hw.add (differentiableOn_const I))
    (fun z hz => disk_denom (h.pos (upper z) (upper_im hz)))

theorem disk_bound (h : Herglotz W) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖disk W z‖ ≤ 1 := by
  have hi := h.pos (upper z) (upper_im hz)
  rw [disk, norm_div, div_le_one (norm_pos_iff.mpr (disk_denom hi)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

theorem upper_real {t : ℝ} (ht : 0 < t) :
    upper ↑((t - 1) / (t + 1)) = I * ↑t := by
  have hp : t + 1 ≠ 0 := by positivity
  have hx : (t - 1) / (t + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hd : 1 - (↑((t - 1) / (t + 1)) : ℂ) ≠ 0 := by
    norm_cast
    exact sub_ne_zero.mpr hx.ne'
  rw [upper, div_eq_iff hd]
  have hpc : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  ring

theorem sample_eq {l : ℕ} (hl : 2 ≤ l)
    (he : W (I * ↑(Sampling.frequency l)) = V (I * ↑(Sampling.frequency l))) :
    disk W ↑(Sampling.node l) = disk V ↑(Sampling.node l) := by
  have hpos : 0 < Sampling.frequency l := lt_of_lt_of_le zero_lt_one (Sampling.frequency_bounds hl).1
  simp only [disk, Sampling.node, upper_real hpos, he]

theorem imaginary_eq (hW : Herglotz W) (hV : Herglotz V)
    (he : ∀ x : ℝ, -1 < x → x < 1 → disk W ↑x = disk V ↑x) {t : ℝ} (ht : 0 < t) :
    W (I * ↑t) = V (I * ↑t) := by
  have ht' : 0 < t + 1 := by positivity
  have eq := he ((t - 1) / (t + 1)) ((lt_div_iff₀ ht').mpr (by linarith))
    ((div_lt_one ht').mpr (by linarith))
  have hi : 0 < (I * ↑t).im := by simpa using ht
  simp only [disk, upper_real ht] at eq
  rw [div_eq_div_iff (disk_denom (hW.pos _ hi)) (disk_denom (hV.pos _ hi))] at eq
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) I_ne_zero)
  apply sub_eq_zero.mp
  calc
    _ = (W (I * ↑t) - I) * (V (I * ↑t) + I) - (V (I * ↑t) - I) * (W (I * ↑t) + I) := by ring
    _ = 0 := sub_eq_zero.mpr eq

end StellarReconstruction.Cayley
