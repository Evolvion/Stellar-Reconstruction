import StellarReconstruction.Uniqueness

/-! A direct uniqueness check for a restricted class of pairs. Any initial
interval of strict one-sided separation is detectable at high frequency,
regardless of what follows it. This result uses no inverse spectral theorem. -/

noncomputable section
namespace StellarReconstruction.InitialInterval

open Set Inverse WeylSolution Reconstruction Spectral

def Separates (f g : ℝ → ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ (∀ x ∈ Icc 0 b, g x ≤ f x) ∧ (∃ x ∈ Icc 0 b, g x < f x)

variable {f g Y P Z Q : ℝ → ℝ} {k b : ℝ}

theorem decreases (hf : Regular f) (hk : 0 < k) (hy : Decaying f k Y P) :
    AntitoneOn Y (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := P) (convex_Ici 0) hy.contY ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hy.dY x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    exact (derivative_neg hf.pos hk hy hx.le).le

/-- Coincident initial impedances and a positive integral discrepancy force
the logarithmic slope on the far side of the layer to be at least linear in k. -/
theorem integral_lower (hf : Regular f) (hg : Regular g) (hk : 0 < k)
    (hy : Decaying f k Y P) (hz : Decaying g k Z Q)
    (hb : 0 < b) (ho : ∀ x ∈ Icc 0 b, g x ≤ f x)
    (he : -P 0 / Y 0 = -Q 0 / Z 0) :
    (∫ x in (0 : ℝ)..b, (f x - g x)) * k * Z b ≤ -Q b := by
  let W := fun x => P x * Z x - Q x * Y x
  let A := fun x => (f x - g x) * (k * (Y x * Z x))
  have sub : uIcc 0 b ⊆ Ici 0 := by rw [uIcc_of_le hb.le]; exact Icc_subset_Ici_self
  have hc : ContinuousOn W (Icc 0 b) :=
    ((hy.contP.fun_mul hz.contY).sub (hz.contP.fun_mul hy.contY)).mono Icc_subset_Ici_self
  have hi : IntervalIntegrable A MeasureTheory.volume 0 b :=
    (((hf.cont.sub hg.cont).fun_mul
      (continuousOn_const.fun_mul (hy.contY.fun_mul hz.contY))).mono sub).intervalIntegrable
  have hd : ∀ x ∈ Ioo 0 b, HasDerivAt W (A x) x := by
    intro x hx
    refine (((hy.dP x hx.1).fun_mul (hz.dY x hx.1)).fun_sub
      ((hz.dP x hx.1).fun_mul (hy.dY x hx.1))).congr_deriv ?_
    unfold A
    ring
  have h0 : W 0 = 0 := by
    rw [div_eq_div_iff (hy.pos 0 le_rfl).ne' (hz.pos 0 le_rfl).ne', neg_mul, neg_mul] at he
    exact sub_eq_zero.mpr (neg_injective he)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hc hd hi
  rw [h0, sub_zero] at heq
  have hl := intervalIntegral.integral_mono_on (f := fun x => (f x - g x) * (k * (Y b * Z b)))
    hb.le (((hf.cont.sub hg.cont).fun_mul continuousOn_const).mono sub).intervalIntegrable hi
    (by
      intro x hx
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (decreases hf hk hy hx.1 hb.le hx.2)
          (decreases hg hk hz hx.1 hb.le hx.2) (hz.pos b hb.le).le (hy.pos x hx.1).le)
          hk.le) (sub_nonneg.mpr (ho x hx)))
  rw [intervalIntegral.integral_mul_const, heq] at hl
  have neg := mul_nonpos_of_nonpos_of_nonneg (derivative_neg hf.pos hk hy hb.le).le
    (hz.pos b hb.le).le
  apply le_of_mul_le_mul_right _ (hy.pos b hb.le)
  unfold W at hl
  nlinarith only [hl, neg]

/-- Local curvature and positivity limit the possible logarithmic slope.
The interval length d is freely selectable, independently of k. -/
theorem slope_upper (hg : Regular g) (hk : 0 < k) (hz : Decaying g k Z Q)
    (hb : 0 < b) {d C : ℝ} (hd : 0 < d) (hc : ∀ x ∈ Icc b (b+d), g x ≤ C) :
    -Q b ≤ (1 / d + k * C * d) * Z b := by
  have sub : Icc b (b+d) ⊆ Ici 0 := fun _ hx => hb.le.trans hx.1
  obtain ⟨x, hx, hq⟩ := exists_hasDerivAt_eq_slope Z Q (lt_add_of_pos_right b hd)
    (hz.contY.mono sub) (fun t ht => hz.dY t (hb.trans ht.1))
  rw [add_sub_cancel_left] at hq
  have hl : -Q x ≤ 1 / d * Z b := by
    rw [hq, ← mul_div_right_comm, one_mul, ← neg_div, div_le_div_iff_of_pos_right hd]
    linarith [hz.pos (b+d) (by linarith)]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope Q (fun u => k * g u * Z u)
    hx.1 (hz.contP.mono (fun _ hu => hb.le.trans hu.1))
    (fun u hu => hz.dP u (hb.trans hu.1))
  rw [eq_div_iff (sub_pos.mpr hx.1).ne'] at he
  have tb : t ∈ Icc b (b+d) := ⟨ht.1.le, (ht.2.trans hx.2).le⟩
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hc t tb) hk.le)
    (decreases hg hk hz hb.le (sub tb) ht.1.le) (hz.pos t (sub tb)).le
    (mul_nonneg hk.le ((hg.pos t (sub tb)).le.trans (hc t tb)))
  have h2 := mul_le_mul h1 (show x - b ≤ d by linarith [hx.2])
    (sub_nonneg.mpr hx.1.le) ((mul_nonneg (mul_nonneg hk.le
      (hg.pos t (sub tb)).le) (hz.pos t (sub tb)).le).trans h1)
  nlinarith only [hl, he, h2]

/-- No ordering is required behind the first interval on which the two
densities are ordered and somewhere distinct. -/
theorem excludes_separation (hf : Regular f) (hg : Regular g)
    {ψ : ℝ → ℝ} (rf : Response f ψ) (rg : Response g ψ) : ¬ Separates f g := by
  rintro ⟨b, hb, ho, he⟩
  let A := ∫ x in (0 : ℝ)..b, (f x - g x)
  have ha : 0 < A := by
    obtain ⟨u, hu, hlt⟩ := he
    exact intervalIntegral.integral_pos hb ((hf.cont.sub hg.cont).mono Icc_subset_Ici_self)
      (fun x hx => sub_nonneg.mpr (ho x (Ioc_subset_Icc_self hx))) ⟨u, hu, sub_pos.mpr hlt⟩
  have sub : Icc b (b+1) ⊆ Ici 0 := fun _ hx => hb.le.trans hx.1
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show b ≤ b+1 by linarith)) (hg.cont.mono sub)
  have hc := hg.pos p (sub hp)
  let d := min 1 (A / (2 * g p))
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d * (2 * g p) ≤ A := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let k := 4 / (d * A)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨U, V, hy, ey⟩ := rf k hk
  obtain ⟨W, D, hz, ez⟩ := rg k hk
  have lo : A * k * W b ≤ -D b := integral_lower hf hg hk hy hz hb ho (ey.trans ez.symm)
  have hi := slope_upper hg hk hz hb hd (C := g p)
    (fun _ hx => hmax (show _ ∈ Icc b (b+1) from ⟨hx.1, hx.2.trans (by linarith)⟩))
  have le := le_of_mul_le_mul_right (lo.trans hi) (hz.pos b hb.le)
  have small := mul_le_mul_of_nonneg_left hd2 hk.le
  have eq : k * A = 4 / d := by unfold k; field_simp
  have pos : 0 < 1 / d := by positivity
  rw [show 4 / d = 4 * (1 / d) by ring] at eq
  nlinarith only [eq, pos, le, small]

/-- Local condition on the difference. It permits equality intervals and
arbitrarily many sign changes, but no immediate oscillation to the right
of a finite point. It is an extra condition, absent from the general theorem. -/
def Nonoscillatory (f g : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∃ b, a < b ∧
    ((∀ z ∈ Icc a b, g z ≤ f z) ∨ (∀ z ∈ Icc a b, f z ≤ g z))

theorem injective_of_nonoscillatory (hf : Regular f) (hg : Regular g)
    {ψ : ℝ → ℝ} (rf : Response f ψ) (rg : Response g ψ)
    (h : Nonoscillatory f g) : EqOn f g (Ici 0) := by
  intro t ht
  by_contra hn
  let S := {z : ℝ | 0 ≤ z ∧ f z ≠ g z}
  have hs : S.Nonempty := ⟨t, ht, hn⟩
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
  · apply excludes_separation hf hg rf rg
    refine ⟨b, h0.trans_lt hlt, ?_, x, ⟨hx.1, hxb.le⟩, (h₁ x hi).lt_of_ne hx.2.symm⟩
    intro z hz
    rcases lt_or_ge z (sInf S) with hlt' | hge
    · exact (pre z hz.1 hlt').symm.le
    exact h₁ z ⟨hge, hz.2⟩
  · apply excludes_separation hg hf rg rf
    refine ⟨b, h0.trans_lt hlt, ?_, x, ⟨hx.1, hxb.le⟩, (h₂ x hi).lt_of_ne hx.2⟩
    intro z hz
    rcases lt_or_ge z (sInf S) with hlt' | hge
    · exact (pre z hz.1 hlt').le
    exact h₂ z ⟨hge, hz.2⟩

end StellarReconstruction.InitialInterval
