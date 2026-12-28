import StellarReconstruction.Pick
import StellarReconstruction.Schur

/-! Finite interpolation on the disk for real data. At each step the
reduced Pick data give an interpolant on a set with one fewer frequency.
Multiplication by a Blaschke factor and a disk automorphism restore the
removed sample. -/

noncomputable section
namespace StellarReconstruction.Interpolate

open Metric Set Pick DiskFactor

variable {s : Finset ℝ} {a : ℝ} {w : ℝ → ℝ}

theorem restore_value {i : ℝ} (ha : 0 < a) (hi : 0 < i) (hne : i ≠ a)
    (hw : |w a| < 1) (hwi : |w i| < 1) :
    mobius (-(w a)) (mobius (node a) ↑(node i) * ↑(reduced w a i)) = ↑(w i) := by
  have hn : (↑(node i) : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using node_abs hi
  have hne' : (↑(node i) : ℂ) ≠ ↑(node a) := by exact_mod_cast node_ne hi ha hne
  have hm : mobius (node a) ↑(node i) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hne') (denom_ne (node_abs ha) hn)
  have he : (↑(reduced w a i) : ℂ) = mobius (w a) ↑(w i) / mobius (node a) ↑(node i) := by
    unfold reduced mobius
    push_cast
    rfl
  rw [he, mul_div_cancel₀ _ hm]
  apply mobius_inverse hw
  simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hwi

/-- Undo one reduction, including a possibly constant interpolant for the
remaining nodes. The product maps into the open disk even if ‖G‖ attains 1. -/
theorem insert_sample (hs : ∀ i ∈ insert a s, 0 < i) (ha : a ∉ s)
    (hw : ∀ i ∈ insert a s, |w i| < 1) {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1)
    (hg : ∀ i ∈ s, G ↑(node i) = ↑(reduced w a i)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1) ∧
      ∀ i ∈ insert a s, F ↑(node i) = ↑(w i) := by
  have hna := node_abs (hs a (Finset.mem_insert_self _ _))
  have hwa := hw a (Finset.mem_insert_self _ _)
  have hneg : |-(w a)| < 1 := by rwa [abs_neg]
  let P := fun z => mobius (node a) z * G z
  have hmap : MapsTo P (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, show P z = mobius (node a) z * G z from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb z hz)).trans_lt
      (mem_ball_zero_iff.mp (maps_disk hna hz))
  have hpd : DifferentiableOn ℂ P (ball 0 1) := (mobius_diff hna).mul hd
  refine ⟨mobius (-(w a)) ∘ P, (mobius_diff hneg).comp hpd hmap,
    fun z hz => (mem_ball_zero_iff.mp (maps_disk hneg (hmap hz))).le, ?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | his
  · simp [P, mobius]
  · have hne : i ≠ a := fun e => ha (e ▸ his)
    dsimp only [Function.comp_apply, P]
    rw [hg i his]
    exact restore_value (hs a (Finset.mem_insert_self _ _)) (hs i hi) hne hwa (hw i hi)

/-- A positive semidefinite Pick matrix gives a bounded holomorphic
interpolant for the given finite set of positive frequencies. -/
theorem interpolate
    (hs : ∀ i ∈ s, 0 < i) (hp : PositiveOn s (kernel w)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1) ∧
      ∀ i ∈ s, F ↑(node i) = ↑(w i) := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _ => 0, differentiableOn_const _, by simp, by simp⟩
  | @insert a s ha ih =>
    by_cases hr : ∃ i ∈ insert a s, |w i| = 1
    · obtain ⟨i, hi, he⟩ := hr
      refine ⟨fun _ => ↑(w i), differentiableOn_const _, ?_, ?_⟩
      · intro _ _
        simpa [Complex.norm_real, Real.norm_eq_abs] using he.le
      · intro j hj
        rw [Schur.rigid hs hp hi he j hj]
    have hw : ∀ i ∈ insert a s, |w i| < 1 := fun i hi =>
      (Schur.bound hs hp hi).lt_of_ne (fun he => hr ⟨i, hi, he⟩)
    have hred := Schur.reduce hs hp ha (hw a (Finset.mem_insert_self _ _))
    obtain ⟨G, hd, hb, hg⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)) hred
    exact insert_sample hs ha hw hd hb hg

end StellarReconstruction.Interpolate
