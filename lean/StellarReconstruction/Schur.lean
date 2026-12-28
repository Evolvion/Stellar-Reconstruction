import StellarReconstruction.Pick

/-! Finite real Pick matrices. Eliminating a strictly internal target gives
the smaller matrix by a diagonal congruence of the Schur complement. -/

noncomputable section
namespace StellarReconstruction.Schur

open Pick

variable {s : Finset ℝ} {a : ℝ} {w : ℝ → ℝ}

theorem denom {x y : ℝ} (hx : |x| < 1) (hy : |y| ≤ 1) : 0 < 1 - x * y := by
  have h : |x * y| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  exact sub_pos.mpr ((le_abs_self _).trans_lt (h.trans_lt hx))

theorem diagonal (hp : PositiveOn s (kernel w)) {i : ℝ} (hi : i ∈ s) :
    0 ≤ kernel w i i := by
  have h := hp (fun j => if j = i then 1 else 0)
  simpa [ite_mul, mul_ite, hi] using h

theorem bound (hs : ∀ i ∈ s, 0 < i) (hp : PositiveOn s (kernel w))
    {i : ℝ} (hi : i ∈ s) : |w i| ≤ 1 := by
  have h := node_abs (hs i hi)
  have he := diagonal hp hi
  rw [kernel, le_div_iff₀ (denom h h.le), zero_mul] at he
  rw [abs_le]
  constructor <;> nlinarith

theorem kernel_symm (w : ℝ → ℝ) (i j : ℝ) : kernel w i j = kernel w j i := by
  rw [kernel, kernel, mul_comm (w i), mul_comm (node i)]

/-- Expand a quadratic form in a new variable t at the pivot a. -/
theorem insert_form (hp : PositiveOn (insert a s) (kernel w)) (ha : a ∉ s)
    (c : ℝ → ℝ) (t : ℝ) :
    0 ≤ t * t * kernel w a a + 2 * t * (∑ j ∈ s, c j * kernel w j a) +
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * kernel w i j := by
  let d := fun j => if j = a then t else c j
  have hd : ∀ i ∈ s, d i = c i := by
    intro i hi
    exact ite_eq_right (show i ≠ a from fun h => ha (h ▸ hi))
  have h := hp d
  rw [Finset.sum_insert ha] at h
  simp only [Finset.sum_insert ha, show d a = t by simp [d], Finset.sum_add_distrib] at h
  have u : (∑ j ∈ s, t * d j * kernel w a j) = t * ∑ j ∈ s, c j * kernel w j a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd j hj, kernel_symm w a j, mul_assoc]
  have v : (∑ i ∈ s, d i * t * kernel w i a) = t * ∑ i ∈ s, c i * kernel w i a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hd i hi, mul_comm (c i), mul_assoc]
  have r : (∑ i ∈ s, ∑ j ∈ s, d i * d j * kernel w i j) =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * kernel w i j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hd i hi, hd j hj]
  rw [u, v, r] at h
  linarith

/-- A zero diagonal entry forces the corresponding off-diagonal entries
to vanish, by varying just the coefficient of the pivot. -/
theorem zero_row (hp : PositiveOn s (kernel w)) (ha : a ∈ s)
    (hz : kernel w a a = 0) {i : ℝ} (hi : i ∈ s) : kernel w i a = 0 := by
  by_cases he : i = a
  · rw [he, hz]
  have hi' : i ∈ s.erase a := Finset.mem_erase.mpr ⟨he, hi⟩
  have hp' : PositiveOn (insert a (s.erase a)) (kernel w) := by
    rwa [Finset.insert_erase ha]
  have hh (t : ℝ) : 0 ≤ 2 * t * kernel w i a + kernel w i i := by
    simpa [hz, ite_mul, mul_ite, hi'] using
      insert_form hp' (Finset.notMem_erase _ _) (fun j => if j = i then 1 else 0) t
  by_contra hn
  have heq : 2 * (-(kernel w i i + 1) / (2 * kernel w i a)) * kernel w i a =
      -(kernel w i i + 1) := by field_simp
  have h := hh (-(kernel w i i + 1) / (2 * kernel w i a))
  rw [heq] at h
  linarith

theorem rigid (hs : ∀ i ∈ s, 0 < i) (hp : PositiveOn s (kernel w))
    (ha : a ∈ s) (hw : |w a| = 1) : ∀ i ∈ s, w i = w a := by
  have hsqa : w a * w a = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hw
    simpa [sq_abs, ← pow_two] using h
  have hz : kernel w a a = 0 := by rw [kernel, hsqa, sub_self, zero_div]
  intro i hi
  have h := zero_row hp ha hz hi
  have hd := denom (node_abs (hs i hi)) (node_abs (hs a ha)).le
  rw [kernel, div_eq_zero_iff] at h
  have hh := h.resolve_right hd.ne'
  linear_combination -(w a) * hh - w i * hsqa

def complement (w : ℝ → ℝ) (a i j : ℝ) : ℝ :=
  kernel w i j - kernel w i a * kernel w j a / kernel w a a

theorem complement_positive (hp : PositiveOn (insert a s) (kernel w))
    (ha : a ∉ s) (hn : kernel w a a ≠ 0) : PositiveOn s (complement w a) := by
  intro c
  let v := ∑ i ∈ s, c i * kernel w i a
  let Q := ∑ i ∈ s, ∑ j ∈ s, c i * c j * kernel w i j
  have h : 0 ≤ (-v / kernel w a a) * (-v / kernel w a a) * kernel w a a +
      2 * (-v / kernel w a a) * v + Q := insert_form hp ha c _
  have hx : 0 ≤ Q - v * v / kernel w a a := by
    convert h using 1
    field_simp
    ring
  have hv : (∑ i ∈ s, ∑ j ∈ s, c i * c j *
      (kernel w i a * kernel w j a / kernel w a a)) = v * v / kernel w a a := by
    unfold v
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [complement, mul_sub, Finset.sum_sub_distrib]
  rw [hv]
  exact hx

/-- The diagonal scale, with the common normalization left outside. -/
def scale (w : ℝ → ℝ) (a i : ℝ) : ℝ :=
  (node i - node a) / (1 - node a * node i) * (1 - w a * w i)

theorem scale_ne (ha : 0 < a) {i : ℝ} (hi : 0 < i) (hia : i ≠ a)
    (hw : |w a| < 1) (hwi : |w i| ≤ 1) : scale w a i ≠ 0 :=
  mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (node_ne hi ha hia))
    (denom (node_abs ha) (node_abs hi).le).ne') (denom hw hwi).ne'

theorem complement_identity (ha : 0 < a) {i j : ℝ} (hi : 0 < i) (hj : 0 < j)
    (hia : i ≠ a) (hja : j ≠ a) (hw : |w a| < 1) (hwi : |w i| ≤ 1) (hwj : |w j| ≤ 1) :
    (1 - w a * w a) * complement w a i j =
      scale w a i * scale w a j * kernel (reduced w a) i j := by
  have hn := node_abs ha
  have h₁ := (denom hn hn.le).ne'
  have h₂ := (denom hw hw.le).ne'
  have h₃ := (denom hn (node_abs hi).le).ne'
  have h₄ := (denom hn (node_abs hj).le).ne'
  have h₅ := (denom (node_abs hi) (node_abs hj).le).ne'
  have h₆ := (denom hw hwi).ne'
  have h₇ := (denom hw hwj).ne'
  have h₈ := sub_ne_zero.mpr (node_ne hi ha hia)
  have h₉ := sub_ne_zero.mpr (node_ne hj ha hja)
  unfold complement scale kernel reduced
  rw [mul_comm (node i) (node a), mul_comm (node j) (node a)]
  field_simp
  rw [← pow_two] at h₂
  rw [mul_comm (node a)] at h₃ h₄
  field_simp
  ring

/-- Schur reduction preserves positivity on the remaining nodes. -/
theorem reduce (hs : ∀ i ∈ insert a s, 0 < i)
    (hp : PositiveOn (insert a s) (kernel w)) (ha : a ∉ s) (hw : |w a| < 1) :
    PositiveOn s (kernel (reduced w a)) := by
  have ha' := hs a (Finset.mem_insert_self _ _)
  have hi : ∀ i ∈ s, 0 < i := fun i h => hs i (Finset.mem_insert_of_mem h)
  have hw' : ∀ i ∈ s, |w i| ≤ 1 := fun i h => bound hs hp (Finset.mem_insert_of_mem h)
  have hne : ∀ i ∈ s, i ≠ a := fun _ h hia => ha (hia ▸ h)
  have hd := denom hw hw.le
  have hka : 0 < kernel w a a := div_pos hd (denom (node_abs ha') (node_abs ha').le)
  have hn : ∀ i ∈ s, scale w a i ≠ 0 :=
    fun i h => scale_ne ha' (hi i h) (hne i h) hw (hw' i h)
  intro c
  have h := mul_nonneg hd.le (complement_positive hp ha hka.ne' (fun i => c i / scale w a i))
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hᵢ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hⱼ => ?_
  rw [mul_left_comm, complement_identity ha' (hi i hᵢ) (hi j hⱼ)
    (hne i hᵢ) (hne j hⱼ) hw (hw' i hᵢ) (hw' j hⱼ)]
  have hnᵢ := hn i hᵢ
  have hnⱼ := hn j hⱼ
  field_simp

end StellarReconstruction.Schur
