import StellarReconstruction.TheoremOne

/-! A direct inverse result under an ordering hypothesis on the *second*
primitives of the string densities. No sign hypothesis on the pointwise
difference of the densities, or on its first integral, is needed. -/

noncomputable section
namespace StellarReconstruction.IntegralInverse

open Set Filter Topology InitialInterval Inverse WeylSolution

variable {f g Y P Z Q : ℝ → ℝ} {k b : ℝ}

def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

theorem primitive_cont (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (primitive f) (Ici 0) := by
  intro x hx
  have hx' : x < x+1 := by linarith
  have h : 0 ≤ x+1 := le_trans hx hx'.le
  have c : ContinuousOn (primitive f) (Icc 0 (x+1)) := by
    rw [← uIcc_of_le h]
    have sub : uIcc 0 (x+1) ⊆ Ici 0 := by rw [uIcc_of_le h]; exact Icc_subset_Ici_self
    exact intervalIntegral.continuousOn_primitive_interval' (hf.mono sub).intervalIntegrable
      left_mem_uIcc
  apply (c x ⟨hx, hx'.le⟩).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (x+1), Iio_mem_nhds hx', fun _ ht => ⟨ht.2, le_of_lt ht.1⟩⟩

theorem primitive_deriv (hf : ContinuousOn f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive f) (f x) x := by
  have sub : uIcc 0 x ⊆ Ici 0 := by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right (hf.mono sub).intervalIntegrable
    ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hf.continuousAt (Ici_mem_nhds hx))

/-- The order criterion compares first moments about a moving endpoint. -/
theorem second_primitive (hf : ContinuousOn f (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    primitive (primitive f) x = ∫ t in (0 : ℝ)..x, (x - t) * f t := by
  let V := fun t => primitive (primitive f) t + (x - t) * primitive f t
  have ca := primitive_cont hf
  have cv : ContinuousOn V (Ici 0) := (primitive_cont ca).fun_add
    ((continuousOn_const.fun_sub continuousOn_id).fun_mul ca)
  have dv : ∀ t ∈ Ioo 0 x, HasDerivAt V ((x - t) * f t) t := by
    intro t ht
    refine ((primitive_deriv ca ht.1).fun_add (((hasDerivAt_const t x).fun_sub
      (hasDerivAt_id' t)).fun_mul (primitive_deriv hf ht.1))).congr_deriv ?_
    ring
  have sub : uIcc 0 x ⊆ Ici 0 := by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self
  have hi : IntervalIntegrable (fun t => (x - t) * f t) MeasureTheory.volume 0 x :=
    (((continuousOn_const.fun_sub continuousOn_id).fun_mul hf).mono sub).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (cv.mono Icc_subset_Ici_self) dv hi]
  simp [V, primitive]

theorem primitive_injective (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : EqOn (primitive f) (primitive g) (Ici 0)) : EqOn f g (Ici 0) := by
  apply EqOn.of_subset_closure _ hf hg Ioi_subset_Ici_self (by rw [closure_Ioi])
  intro x hx
  have e : primitive f =ᶠ[𝓝 x] primitive g := by
    filter_upwards [Ici_mem_nhds (show 0 < x from hx)] with t ht using h ht
  exact (primitive_deriv hf hx).unique ((primitive_deriv hg hx).congr_of_eventuallyEq e)

/-- Only the first interval with a discrepancy matters. Beyond that
interval the functions may cross arbitrarily often. -/
def OrderedStart (f g : ℝ → ℝ) : Prop :=
  EqOn f g (Ici 0) ∨ Separates f g ∨ Separates g f

theorem orderedStart_of_nonoscillatory (h : Nonoscillatory f g) : OrderedStart f g := by
  by_cases he : EqOn f g (Ici 0)
  · exact Or.inl he
  right
  let S := {z : ℝ | 0 ≤ z ∧ f z ≠ g z}
  have hs : S.Nonempty := by
    by_contra hn
    exact he (fun z hz => by_contra fun ne => hn ⟨z, hz, ne⟩)
  have hb : BddBelow S := ⟨0, fun _ hz => hz.1⟩
  have h0 := Real.sInf_nonneg (s := S) (fun _ hz => hz.1)
  obtain ⟨b, hlt, ho⟩ := h (sInf S) h0
  obtain ⟨x, hx, hxb⟩ := exists_lt_of_csInf_lt hs hlt
  have hi : x ∈ Icc (sInf S) b := ⟨csInf_le hb hx, hxb.le⟩
  have pre : ∀ z, 0 ≤ z → z < sInf S → f z = g z := by
    intro z hz hsmall
    by_contra ne
    exact hsmall.not_ge (csInf_le hb (show z ∈ S from ⟨hz, ne⟩))
  rcases ho with h₁ | h₂
  · left
    refine ⟨b, h0.trans_lt hlt, ?_, x, ⟨hx.1, hxb.le⟩, (h₁ x hi).lt_of_ne hx.2.symm⟩
    intro z hz
    rcases lt_or_ge z (sInf S) with hlt' | hge
    · exact (pre z hz.1 hlt').symm.le
    exact h₁ z ⟨hge, hz.2⟩
  · right
    refine ⟨b, h0.trans_lt hlt, ?_, x, ⟨hx.1, hxb.le⟩, (h₂ x hi).lt_of_ne hx.2⟩
    intro z hz
    rcases lt_or_ge z (sInf S) with hlt' | hge
    · exact (pre z hz.1 hlt').le
    exact h₂ z ⟨hge, hz.2⟩

theorem separates_primitive (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : Separates f g) : Separates (primitive f) (primitive g) := by
  obtain ⟨b, hb, ho, u, hu, hlt⟩ := h
  refine ⟨b, hb, ?_, b, ⟨hb.le, le_rfl⟩, ?_⟩
  · intro x hx
    have sub : uIcc 0 x ⊆ Ici 0 := by rw [uIcc_of_le hx.1]; exact Icc_subset_Ici_self
    exact intervalIntegral.integral_mono_on hx.1 (hg.mono sub).intervalIntegrable
      (hf.mono sub).intervalIntegrable (fun z hz => ho z ⟨hz.1, hz.2.trans hx.2⟩)
  · have sub : uIcc 0 b ⊆ Ici 0 := by rw [uIcc_of_le hb.le]; exact Icc_subset_Ici_self
    have pos := intervalIntegral.integral_pos hb ((hf.sub hg).mono Icc_subset_Ici_self)
      (fun x hx => sub_nonneg.mpr (ho x (Ioc_subset_Icc_self hx))) ⟨u, hu, sub_pos.mpr hlt⟩
    change 0 < ∫ t in (0 : ℝ)..b, f t - g t at pos
    rw [intervalIntegral.integral_sub (hf.mono sub).intervalIntegrable
      (hg.mono sub).intervalIntegrable] at pos
    exact sub_pos.mp pos

theorem orderedStart_primitive (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : OrderedStart f g) : OrderedStart (primitive f) (primitive g) := by
  rcases h with he | h₁ | h₂
  · left
    intro x hx
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact he.mono Icc_subset_Ici_self
  · exact Or.inr (Or.inl (separates_primitive hf hg h₁))
  · exact Or.inr (Or.inr (separates_primitive hg hf h₂))

/-- Twice-integrated Wronskian estimate. The product YZ is convex, so
the correction leaves a nonnegative derivative on the entire prefix. -/
theorem slope_lower (hf : Regular f) (hg : Regular g) (hk : 0 < k)
    (hy : Decaying f k Y P) (hz : Decaying g k Z Q)
    (hb : 0 < b) (ho : ∀ x ∈ Icc 0 b, primitive (primitive g) x ≤ primitive (primitive f) x)
    (he : -P 0 / Y 0 = -Q 0 / Z 0) :
    (primitive f b - primitive g b) * k * Z b ≤ -Q b := by
  let A := fun x => primitive f x - primitive g x
  let H := fun x => primitive (primitive f) x - primitive (primitive g) x
  let D := fun x => P x * Z x - Q x * Y x - k * A x * (Y x * Z x) +
    k * H x * (P x * Z x + Q x * Y x)
  let B := fun x => k * H x * (k * f x * Y x * Z x + k * g x * Z x * Y x + 2 * (P x * Q x))
  have cf := primitive_cont hf.cont
  have cg := primitive_cont hg.cont
  have ca : ContinuousOn A (Ici 0) := cf.sub cg
  have ch : ContinuousOn H (Ici 0) := (primitive_cont cf).sub (primitive_cont cg)
  have cp := hy.contP.fun_mul hz.contY
  have cq := hz.contP.fun_mul hy.contY
  have cd : ContinuousOn D (Ici 0) :=
    ((cp.fun_sub cq).fun_sub ((continuousOn_const.fun_mul ca).fun_mul
      (hy.contY.fun_mul hz.contY))).fun_add
      ((continuousOn_const.fun_mul ch).fun_mul (cp.fun_add cq))
  have inc : MonotoneOn D (Icc 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := B) (convex_Icc 0 b)
      (cd.mono Icc_subset_Ici_self) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have da : HasDerivAt A (f x - g x) x :=
        (primitive_deriv hf.cont hx.1).fun_sub (primitive_deriv hg.cont hx.1)
      have dh : HasDerivAt H (A x) x :=
        (primitive_deriv cf hx.1).fun_sub (primitive_deriv cg hx.1)
      have dp := (hy.dP x hx.1).fun_mul (hz.dY x hx.1)
      have dq := (hz.dP x hx.1).fun_mul (hy.dY x hx.1)
      have dyz := (hy.dY x hx.1).fun_mul (hz.dY x hx.1)
      apply HasDerivAt.hasDerivWithinAt
      refine (((dp.fun_sub dq).fun_sub ((da.const_mul k).fun_mul dyz)).fun_add
        ((dh.const_mul k).fun_mul (dp.fun_add dq))).congr_deriv ?_
      unfold B
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have h := hx.1.le
      have nn : 0 ≤ H x := sub_nonneg.mpr (ho x (Ioo_subset_Icc_self hx))
      have ht := mul_nonneg_of_nonpos_of_nonpos (derivative_neg hf.pos hk hy h).le
        (derivative_neg hg.pos hk hz h).le
      have := hf.pos x h
      have := hg.pos x h
      have := hy.pos x h
      have := hz.pos x h
      unfold B
      positivity
  have h0 : D 0 = 0 := by
    rw [div_eq_div_iff (hy.pos 0 le_rfl).ne' (hz.pos 0 le_rfl).ne', neg_mul, neg_mul] at he
    simp [D, A, H, primitive, neg_injective he]
  have hl := h0.symm.le.trans (inc (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le)
  have neg := mul_nonpos_of_nonpos_of_nonneg (derivative_neg hf.pos hk hy hb.le).le
    (hz.pos b hb.le).le
  have corr := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le
    (show 0 ≤ H b from sub_nonneg.mpr (ho b ⟨hb.le, le_rfl⟩))) (add_nonpos neg
      (mul_nonpos_of_nonpos_of_nonneg (derivative_neg hg.pos hk hz hb.le).le (hy.pos b hb.le).le))
  apply le_of_mul_le_mul_right _ (hy.pos b hb.le)
  change A b * k * Z b * Y b ≤ _
  unfold D at hl
  nlinarith only [hl, neg, corr]

/-- Coincident boundary slopes on an unbounded set of positive parameters. -/
def CommonSamples (f g : ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ k u, L < k ∧ Slope f k u ∧ Slope g k u

theorem excludes_separation (hf : Regular f) (hg : Regular g) (hs : CommonSamples f g) :
    ¬ Separates (primitive (primitive f)) (primitive (primitive g)) := by
  rintro ⟨r, _, ho, t, ht, hlt⟩
  let A := fun x => primitive f x - primitive g x
  let H := fun x => primitive (primitive f) x - primitive (primitive g) x
  have ha := primitive_cont hf.cont
  have hb := primitive_cont hg.cont
  have h0 : H 0 = 0 := by simp [H, primitive]
  have ht' : 0 < H t := sub_pos.mpr hlt
  have pt : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact ht'.ne h0.symm)
  obtain ⟨b, hbt, eq⟩ := exists_hasDerivAt_eq_slope H A pt
    (((primitive_cont ha).sub (primitive_cont hb)).mono Icc_subset_Ici_self)
    (fun x hx => (primitive_deriv ha hx.1).fun_sub (primitive_deriv hb hx.1))
  have pos : 0 < A b := by rw [eq, h0, sub_zero, sub_zero]; exact div_pos ht' pt
  have sub : Icc b (b+1) ⊆ Ici 0 := fun _ hx => hbt.1.le.trans hx.1
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show b ≤ b+1 by linarith)) (hg.cont.mono sub)
  have hc := hg.pos p (sub hp)
  let d := min 1 (A b / (2 * g p))
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d * (2 * g p) ≤ A b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hL : 0 < 2 / d / A b := by positivity
  obtain ⟨k, u, hku, ⟨Y, P, hy, ey⟩, ⟨Z, Q, hz, ez⟩⟩ := hs _ hL
  have hk := hL.trans hku
  have lo : A b * k * Z b ≤ -Q b := slope_lower hf hg hk hy hz hbt.1
    (fun x hx => ho x ⟨hx.1, hx.2.trans (hbt.2.le.trans ht.2)⟩) (ey.trans ez.symm)
  have hi := slope_upper hg hk hz hbt.1 hd (C := g p)
    (fun _ hx => hmax (show _ ∈ Icc b (b+1) from ⟨hx.1, hx.2.trans (by linarith)⟩))
  have le := le_of_mul_le_mul_right (lo.trans hi) (hz.pos b hbt.1.le)
  have large := (div_lt_iff₀ pos).mp hku
  rw [show 2 / d = 2 * (1 / d) by ring] at large
  nlinarith only [le, large, mul_le_mul_of_nonneg_left hd2 hk.le]

/-- Equality of twice-integrated densities or a nontrivial initial
ordering of these primitives. This allows immediate changes of sign
in the density difference. -/
def OrderedPrimitives (f g : ℝ → ℝ) : Prop :=
  OrderedStart (primitive (primitive f)) (primitive (primitive g))

theorem of_nonoscillatory (hf : Regular f) (hg : Regular g)
    (h : Nonoscillatory f g) : OrderedPrimitives f g :=
  orderedStart_primitive (primitive_cont hf.cont) (primitive_cont hg.cont)
    (orderedStart_primitive hf.cont hg.cont (orderedStart_of_nonoscillatory h))

theorem injective (hf : Regular f) (hg : Regular g)
    (hs : CommonSamples f g) (ho : OrderedPrimitives f g) : EqOn f g (Ici 0) := by
  rcases ho with he | h₁ | h₂
  · exact primitive_injective hf.cont hg.cont
      (primitive_injective (primitive_cont hf.cont) (primitive_cont hg.cont) he)
  · exact (excludes_separation hf hg hs h₁).elim
  · apply (excludes_separation hg hf _ h₂).elim
    intro L hL
    obtain ⟨k, u, hk, hx, hy⟩ := hs L hL
    exact ⟨k, u, hk, hy, hx⟩

open Reconstruction Areal TheoremOne Spectral

variable {ι : Type*} {a M r s t : ℝ} {x y : Profile} {X Y : Fields}

theorem matched_samples (l : ι → ℕ) (hl : ∀ n : ℕ, ∃ i, n ≤ l i)
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : CommonSamples f g := by
  intro L hL
  obtain ⟨n, hn⟩ := exists_nat_gt (L + 2)
  obtain ⟨i, hi⟩ := hl n
  refine ⟨eigenvalue (l i), _, ?_, (transfer_slope (ex i)).2, (transfer_slope (ey i)).2⟩
  have h : L + 2 < (l i : ℝ) := hn.trans_le (by exact_mod_cast hi)
  unfold eigenvalue
  nlinarith

/-- An alternative to the general inverse step. Under the ordering
condition on second primitives, any unbounded family of multipoles
suffices, even when the sum of their reciprocals converges. -/
theorem single_star (ho : OrderedPrimitives f g)
    (hx : Candidate a M r f x) (hy : Candidate a M r g y)
    (hc : Tendsto x.r atTop (𝓝 0)) (ru : Represents x r X) (rv : Represents y r Y)
    (sx : Surface x s) (sy : Surface y t)
    (l : ι → ℕ) (hl : ∀ n : ℕ, ∃ i, n ≤ l i)
    (B : ι → Basis) (d : ι → ℝ)
    (ex : ∀ i, Matches f (eigenvalue (l i)) (B i) (d i))
    (ey : ∀ i, Matches g (eigenvalue (l i)) (B i) (d i)) : Recovered x y s t r X Y := by
  have he := injective hx.regular hy.regular (matched_samples l hl B d ex ey) ho
  obtain ⟨ξ, cx, bx⟩ := background_in_depth hx
  obtain ⟨η, cy, by'⟩ := background_in_depth hy
  exact recover hx (Depth.unique_from_string hx.regular.cont hx.regular.pos he cx cy bx by'
    hx.sphere hy.sphere) hc ru rv sx sy

end StellarReconstruction.IntegralInverse
