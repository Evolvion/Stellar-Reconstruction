import StellarReconstruction.DiskFactor
import StellarReconstruction.Cayley

/-! Section IV. Uniqueness by finite Schwarz factorizations. -/

noncomputable section
namespace StellarReconstruction.Blaschke

open Metric DiskFactor Sampling Cayley

def weight (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) / 8

theorem weight_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < weight z := by
  have hn := mem_ball_zero_iff.mp hz
  have h := (sq_lt_one_iff_abs_lt_one ‖z‖).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
  exact div_pos (sub_pos.mpr h) (by norm_num)

/-- A single factor compensates for its node's contribution to the sum. -/
theorem factor_estimate {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖mobius a z‖ + weight z * (1 - a) ≤ 1 := by
  have ha' : |a| < 1 := by rwa [abs_of_nonneg ha]
  have hz' := mem_ball_zero_iff.mp hz
  have hn := mem_ball_zero_iff.mp (maps_disk ha' hz)
  have hd : ‖1 - (a : ℂ) * z‖ ≤ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    nlinarith
  have he : (1 - ‖mobius a z‖ ^ 2) * ‖1 - (a : ℂ) * z‖ ^ 2 =
      (1 - a ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [← norm_gap a z, mobius, norm_div]
    have hn' := norm_ne_zero_iff.mpr (denom_ne ha' hz)
    rw [sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn')]
  have hw := weight_pos hz
  have h1 : 0 ≤ 1 - ‖mobius a z‖ ^ 2 := by nlinarith [norm_nonneg (mobius a z)]
  have h2 : ‖1 - (a : ℂ) * z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - (a : ℂ) * z)]
  have cmp := mul_le_mul_of_nonneg_left h2 h1
  rw [he] at cmp
  unfold weight at *
  have ha2 : 1 - a ≤ 1 - a ^ 2 := by nlinarith
  have cl := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ 1 - ‖z‖ ^ 2 by linarith)
  nlinarith [sq_nonneg (1 - ‖mobius a z‖)]

variable {ι : Type*} {a : ι → ℝ} {M : ℝ} {f : ℂ → ℂ}

/-- The upper bound works simultaneously for every finite subset of zeros. -/
theorem finite_estimate (ha : ∀ i, 0 ≤ a i) (hlt : ∀ i, a i < 1)
    (inj : Function.Injective a) (s : Finset ι) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (h0 : ∀ i ∈ s, f ↑(a i) = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ * (1 + weight z * ∑ i ∈ s, (1 - a i)) ≤ M := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using hb z hz
  | @insert i s hi ih =>
    obtain ⟨g, hg, bound, fac⟩ :=
      remove_zero (ha i) (hlt i) hf hb (h0 i (Finset.mem_insert_self i s))
    have ha' : ∀ j, |a j| < 1 := fun j => by rw [abs_of_nonneg (ha j)]; exact hlt j
    have zero : ∀ j ∈ s, g ↑(a j) = 0 := by
      intro j hj
      have hmem : (a j : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact ha' j
      have ne : (a j : ℂ) - (a i : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (inj.ne (by rintro rfl; contradiction)))
      have eq := h0 j (Finset.mem_insert_of_mem hj)
      rw [fac _ hmem] at eq
      exact (mul_eq_zero.mp eq).resolve_left (div_ne_zero ne (denom_ne (ha' i) hmem))
    have weak : ‖f z‖ ≤ ‖g z‖ := by
      rw [fac z hz, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp (maps_disk (ha' i) hz)).le
    have drop : ‖f z‖ + weight z * (1 - a i) * ‖g z‖ ≤ ‖g z‖ := by
      rw [fac z hz, norm_mul, ← add_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (factor_estimate (ha i) (hlt i) hz)
    rw [Finset.sum_insert hi]
    apply le_trans _ (ih hg bound zero)
    have hw := weight_pos hz
    have hs : 0 ≤ ∑ j ∈ s, (1 - a j) := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hlt j).le
    have hw' : 0 ≤ weight z * ((1 - a i) + ∑ j ∈ s, (1 - a j)) :=
      mul_nonneg hw.le (add_nonneg (sub_nonneg.mpr (hlt i).le) hs)
    nlinarith only [drop, mul_le_mul_of_nonneg_right weak hw']

theorem zero_on_disk (ha : ∀ i, 0 ≤ a i) (hlt : ∀ i, a i < 1)
    (inj : Function.Injective a) (div : ¬ Summable (fun i => 1 - |a i|))
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (h0 : ∀ i, f ↑(a i) = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f z = 0 := by
  by_contra hne
  apply div
  simp_rw [abs_of_nonneg (ha _)]
  refine summable_of_sum_le (c := M / (‖f z‖ * weight z))
    (fun i => sub_nonneg.mpr (hlt i).le) ?_
  intro s
  apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hne) (weight_pos hz))).mpr
  have h := finite_estimate ha hlt inj s hf hb (fun i _ => h0 i) hz
  nlinarith only [h, norm_nonneg (f z)]

/-- The arithmetic condition forces equality on the whole positive imaginary axis. -/
theorem imaginary_unique {W V : ℂ → ℂ} (hW : Herglotz W) (hV : Herglotz V)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |node (l i)|))
    (hs : ∀ i, W (Complex.I * ↑(frequency (l i))) = V (Complex.I * ↑(frequency (l i))))
    {t : ℝ} (ht : 0 < t) : W (Complex.I * ↑t) = V (Complex.I * ↑t) := by
  have inj : Function.Injective (fun i => node (l i)) := by
    intro i j he
    apply hinj
    rcases lt_trichotomy (l i) (l j) with h | h | h
    · exact ((node_strict (hl i) h).ne he).elim
    · exact h
    · exact ((node_strict (hl j) h).ne he.symm).elim
  have bd : ∀ z ∈ ball (0 : ℂ) 1, ‖(disk W - disk V) z‖ ≤ 2 := by
    intro z hz
    exact (norm_sub_le _ _).trans (by linarith [disk_bound hW z hz, disk_bound hV z hz])
  apply imaginary_eq hW hV _ ht
  intro x hx hx'
  have hm : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨hx, hx'⟩
  apply sub_eq_zero.mp
  exact zero_on_disk (fun i => (node_bounds (hl i)).1) (fun i => (node_bounds (hl i)).2.1)
    inj hd ((disk_diff hW).sub (disk_diff hV)) bd
    (fun i => sub_eq_zero.mpr (sample_eq (hl i) (hs i))) hm

end StellarReconstruction.Blaschke
