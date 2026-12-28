import StellarReconstruction.Pick

/-! Section IV. The string equation implies positivity of every finite Pick matrix.
The derivative of the quadratic form on a truncated string is the negative of
the summed square energy density, and the form vanishes at infinite depth. -/

noncomputable section
namespace StellarReconstruction.Energy

open Set Filter Topology WeylSolution Inverse Pick

variable {f ψ : ℝ → ℝ} {Y P : ℝ → ℝ → ℝ} {i j : ℝ} {s : Finset ℝ}

/-- The two decaying modes may have different spectral parameters. -/
theorem mixed_decay {U V R S : ℝ → ℝ} (hf : Regular f) (hi : 0 < i)
    (hu : Decaying f i U R) (hv : Decaying f j V S) :
    Tendsto (fun x => R x * V x) atTop (𝓝 0) := by
  have lo : Tendsto (fun x => R 0 * V x) atTop (𝓝 0) := by
    simpa only [mul_zero] using hv.decay.const_mul (R 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right
      (derivative_monotone hf.pos hi hu (mem_Ici.mpr le_rfl) hx hx) (hv.pos x hx).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonpos_of_nonpos_of_nonneg (derivative_neg hf.pos hi hu hx).le (hv.pos x hx).le

/-- Symmetric bilinear concomitant, scaled by the product of the frequencies. -/
def pair (Y P : ℝ → ℝ → ℝ) (i j x : ℝ) : ℝ :=
  -(j * (P i x * Y j x) + i * (P j x * Y i x)) / (i + j)

theorem pair_deriv (hi : 0 < i) (hj : 0 < j) (yi : Decaying f (i ^ 2) (Y i) (P i))
    (yj : Decaying f (j ^ 2) (Y j) (P j)) (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => a * b * pair Y P i j z)
      (-(f x * ((a * i * Y i x) * (b * j * Y j x)) + (a * P i x) * (b * P j x))) x := by
  have h₁ := ((yi.dP x hx).fun_mul (yj.dY x hx)).const_mul j
  have h₂ := ((yj.dP x hx).fun_mul (yi.dY x hx)).const_mul i
  unfold pair
  convert (((h₁.fun_add h₂).fun_neg.div_const (i + j)).const_mul (a * b)) using 1
  have h : i + j ≠ 0 := (add_pos hi hj).ne'
  field_simp
  ring

theorem pair_decay (hf : Regular f) (hi : 0 < i) (hj : 0 < j)
    (yi : Decaying f (i ^ 2) (Y i) (P i)) (yj : Decaying f (j ^ 2) (Y j) (P j)) :
    Tendsto (pair Y P i j) atTop (𝓝 0) := by
  have h₁ := (mixed_decay hf (sq_pos_of_pos hi) yi yj).const_mul j
  have h₂ := (mixed_decay hf (sq_pos_of_pos hj) yj yi).const_mul i
  unfold pair
  simpa only [mul_zero, add_zero, neg_zero, zero_div] using
    (h₁.add h₂).neg.div_const (i + j)

theorem square_sum (s : Finset ℝ) (u v : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ i ∈ s, ∑ j ∈ s, -(d * (u i * u j) + v i * v j)) ≤ 0 := by
  have h : 0 ≤ d * (∑ i ∈ s, u i) ^ 2 + (∑ i ∈ s, v i) ^ 2 :=
    add_nonneg (mul_nonneg hd (sq_nonneg _)) (sq_nonneg _)
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, neg_nonpos, ← sq]
  exact h

theorem pair_positive (hf : Regular f) (hs : ∀ i ∈ s, 0 < i)
    (hy : ∀ i ∈ s, Decaying f (i ^ 2) (Y i) (P i)) :
    PositiveOn s (fun i j => pair Y P i j 0) := by
  intro c
  let W := fun x => ∑ i ∈ s, ∑ j ∈ s, c i * c j * pair Y P i j x
  let A := fun x i => c i * i * Y i x
  let B := fun x i => c i * P i x
  have anti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => ∑ i ∈ s, ∑ j ∈ s, -(f x * (A x i * A x j) + B x i * B x j))
      (convex_Ici 0) ?_ ?_ ?_
    · unfold W
      refine continuousOn_finsetSum s fun i hi => continuousOn_finsetSum s fun j hj => ?_
      have yi := hy i hi
      have yj := hy j hj
      unfold pair
      exact continuousOn_const.fun_mul (((continuousOn_const.fun_mul
        (yi.contP.fun_mul yj.contY)).fun_add (continuousOn_const.fun_mul
        (yj.contP.fun_mul yi.contY))).neg.div_const (i + j))
    · intro x hx
      rw [interior_Ici] at hx
      exact (HasDerivAt.fun_sum fun i hi => HasDerivAt.fun_sum fun j hj =>
        pair_deriv (hs i hi) (hs j hj) (hy i hi) (hy j hj) (c i) (c j) hx).hasDerivWithinAt
    · intro x hx
      exact square_sum s (A x) (B x) (hf.pos x (interior_subset hx)).le
  have lim : Tendsto W atTop (𝓝 0) := by
    have h : ∀ i ∈ s, ∀ j ∈ s,
        Tendsto (fun x => c i * c j * pair Y P i j x) atTop (𝓝 0) := by
      intro i hi j hj
      simpa only [mul_zero] using
        (pair_decay hf (hs i hi) (hs j hj) (hy i hi) (hy j hj)).const_mul (c i * c j)
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum s (fun i hi => tendsto_finsetSum s (h i hi))
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact anti (mem_Ici.mpr le_rfl) hx hx

/-- Cayley transformation of the string response matrix. -/
theorem kernel_formula (hi : 0 < i) (hj : 0 < j) (h₁ : 0 < ψ (i ^ 2)) (h₂ : 0 < ψ (j ^ 2)) :
    kernel (value ψ) i j =
      ((i + 1) / (ψ (i ^ 2) + i)) * ((j + 1) / (ψ (j ^ 2) + j)) *
        ((j * ψ (i ^ 2) + i * ψ (j ^ 2)) / (i + j)) := by
  have hn : 1 - node i * node j = (2 * (i + j)) / ((i + 1) * (j + 1)) := by
    unfold node
    field_simp
    ring
  have hw : 1 - value ψ i * value ψ j =
      (2 * (j * ψ (i ^ 2) + i * ψ (j ^ 2))) / ((ψ (i ^ 2) + i) * (ψ (j ^ 2) + j)) := by
    unfold value
    field_simp
    ring
  rw [kernel, hn, hw]
  field_simp

theorem positive (hf : Regular f) (hr : Response f ψ) (s : Finset ℝ) (hs : ∀ i ∈ s, 0 < i) :
    PositiveOn s (kernel (value ψ)) := by
  have h : ∀ i : ℝ, ∃ U V : ℝ → ℝ, i ∈ s →
      Decaying f (i ^ 2) U V ∧ -V 0 / U 0 = ψ (i ^ 2) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨U, V, hu⟩ := hr (i ^ 2) (sq_pos_of_pos (hs i hi))
      exact ⟨U, V, fun _ => hu⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose Y P he using h
  have hy : ∀ i ∈ s, Decaying f (i ^ 2) (Y i) (P i) := fun i hi => (he i hi).1
  have hψ : ∀ i ∈ s, 0 < ψ (i ^ 2) := by
    intro i hi
    rw [← (he i hi).2]
    exact div_pos (neg_pos.mpr (derivative_neg hf.pos (sq_pos_of_pos (hs i hi))
      (hy i hi) le_rfl)) ((hy i hi).pos _ le_rfl)
  intro c
  let d := fun i => c i * ((i + 1) / (ψ (i ^ 2) + i)) / Y i 0
  refine le_trans (pair_positive hf hs hy d) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have yi := ((hy i hi).pos 0 le_rfl).ne'
  have yj := ((hy j hj).pos 0 le_rfl).ne'
  have pi := (div_eq_iff yi).mp (he i hi).2
  have pj := (div_eq_iff yj).mp (he j hj).2
  have eh : pair Y P i j 0 =
      Y i 0 * Y j 0 * ((j * ψ (i ^ 2) + i * ψ (j ^ 2)) / (i + j)) := by
    rw [pair, ← mul_div_assoc, neg_add, ← mul_neg, ← neg_mul, pi, ← mul_neg, ← neg_mul, pj]
    ring
  dsimp only
  rw [kernel_formula (hs i hi) (hs j hj) (hψ i hi) (hψ j hj), eh]
  unfold d
  field_simp

end StellarReconstruction.Energy
