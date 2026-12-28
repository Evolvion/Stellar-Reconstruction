import StellarReconstruction.TransferSeries
import StellarReconstruction.InverseContinuum
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Sharp exponential type in optical depth. The bound is uniform on
vertical lines in the complex frequency plane. -/

noncomputable section
namespace StellarReconstruction.TransferEnergy

open Set Filter Topology Inverse InverseContinuum Depth TransferSeries

structure Pair (f : ℝ → ℝ) (z : ℂ) (U V : ℝ → ℂ) : Prop where
  cu : ContinuousOn U (Ici 0)
  cv : ContinuousOn V (Ici 0)
  du : ∀ t, 0 < t → HasDerivAt U (z * V t) t
  dv : ∀ t, 0 < t → HasDerivAt V (z * (f t : ℂ) * U t) t

variable {f : ℝ → ℝ} {x C : ℝ} {S : Set ℝ} {z : ℂ} {U V : ℝ → ℂ}

theorem mixed (u v z : ℂ) (q : ℝ) :
    q * (2 * inner ℝ u (z * v)) + 2 * inner ℝ v (z * q * u) =
      4 * q * z.re * inner ℝ u v := by
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem estimate (u v z : ℂ) {q d C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hd : |d| ≤ C * q) :
    d * ‖u‖ ^ 2 + q * (2 * inner ℝ u (z * v)) + 2 * inner ℝ v (z * q * u) ≤
      (C + 2 * |z.re| * Real.sqrt q) * (q * ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have ha : z.re * inner ℝ u v ≤ |z.re| * (‖u‖ * ‖v‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have he : 2 * Real.sqrt q * (‖u‖ * ‖v‖) ≤ q * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have e := sq_nonneg (Real.sqrt q * ‖u‖ - ‖v‖)
    rw [sub_sq, mul_pow, Real.sq_sqrt hq.le] at e
    linarith
  have hb := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 2 * |z.re| * Real.sqrt q by positivity)
  have ht := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4 * q by positivity)
  have hu := mul_le_mul_of_nonneg_right ((le_abs_self d).trans hd) (sq_nonneg ‖u‖)
  rw [add_assoc, mixed]
  have re : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  linear_combination hb + ht + hu + mul_nonneg hC (sq_nonneg ‖v‖) -
    4 * |z.re| * ‖u‖ * ‖v‖ * re

theorem energy (hf : Regular f) (hx : 0 ≤ x) (hC : 0 ≤ C) (hs : S.Finite)
    (control : Controlled f x C S) (p : Pair f z U V) :
    f x * ‖U x‖ ^ 2 ≤ (f 0 * ‖U 0‖ ^ 2 + ‖V 0‖ ^ 2) *
      Real.exp (C * x + 2 * |z.re| * depth f x) := by
  let E := fun t => f t * ‖U t‖ ^ 2 + ‖V t‖ ^ 2
  let H := fun t => C * t + 2 * |z.re| * depth f t
  have ce : ContinuousOn E (Icc 0 x) :=
    ((hf.cont.mul (p.cu.norm.pow 2)).add (p.cv.norm.pow 2)).mono Icc_subset_Ici_self
  have cd : ContinuousOn (depth f) (Icc 0 x) := by
    have hu := hf.cont.sqrt.mono (show Icc 0 x ⊆ Ici 0 from Icc_subset_Ici_self)
    rw [← uIcc_of_le hx] at hu ⊢
    exact intervalIntegral.continuousOn_primitive_interval hu.integrableOn_Icc
  have ch : ContinuousOn H (Icc 0 x) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul cd)
  have he : AntitoneOn (fun t => E t * Real.exp (-(H t))) (Icc 0 x) := by
    refine InverseContinuum.piecewise hs (ce.fun_mul (Real.continuous_exp.comp_continuousOn ch.neg)) ?_
    intro t ht hn
    obtain ⟨d, hdt, hd⟩ := control t ht hn
    have du := p.du t ht.1
    have dv := p.dv t ht.1
    have de := (hdt.fun_mul du.norm_sq).fun_add dv.norm_sq
    have sub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Ici_self
    have dt : HasDerivAt (depth f) (Real.sqrt (f t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hf.cont.sqrt.mono sub).intervalIntegrable
        ((hf.cont.sqrt.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
        (hf.cont.sqrt.continuousAt (Ici_mem_nhds ht.1))
    have dh : HasDerivAt H (C + 2 * |z.re| * Real.sqrt (f t)) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul C).fun_add
        (dt.const_mul (2 * |z.re|)))
    refine ⟨_, de.fun_mul dh.fun_neg.exp, ?_⟩
    have e := estimate (U t) (V t) z (hf.pos t ht.1.le) hC hd
    exact by linarith only [mul_le_mul_of_nonneg_right e (Real.exp_pos (-(H t))).le]
  have hb := he (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have h0 : H 0 = 0 := by simp [H, depth]
  simp only [h0, Real.exp_zero, div_one, Real.exp_neg, ← div_eq_mul_inv] at hb
  exact (le_add_of_nonneg_right (sq_nonneg ‖V x‖)).trans
    ((div_le_iff₀ (Real.exp_pos _)).mp hb)

theorem column_pair (hf : Regular f) (z : ℂ) :
    Pair f z (eval f false z) (eval f true z) := by
  refine ⟨spatial_cont hf _ z, spatial_cont hf _ z, ?_, ?_⟩
  · intro t ht
    simpa [Volterra.weight] using spatial_deriv hf false z ht
  · intro t ht
    exact spatial_deriv hf true z ht

theorem column_bound (hf : Regular f) (hx : 0 ≤ x) (hC : 0 ≤ C) (hs : S.Finite)
    (control : Controlled f x C S) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, ‖eval f false z x‖ ≤ K * Real.exp (|z.re| * depth f x) := by
  let k := (f 0 + 1) * Real.exp (C * x) / f x
  have hx' := hf.pos x hx
  have h0 := hf.pos 0 le_rfl
  have hk : 0 < k := by unfold k; positivity
  refine ⟨Real.sqrt k, Real.sqrt_pos.mpr hk, ?_⟩
  intro z
  have h := energy hf hx hC hs control (column_pair hf z)
  rw [TransferSeries.initial hf, TransferSeries.initial hf, norm_one, one_pow, mul_one,
    Real.exp_add, mul_assoc (2 : ℝ), two_mul, Real.exp_add] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hk.le, pow_two (Real.exp _), show k =
    (f 0 + 1) * Real.exp (C * x) / f x from rfl, div_mul_eq_mul_div, le_div_iff₀ hx']
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

variable {W T : ℝ → ℂ}

theorem combine (p : Pair f z U V) (q : Pair f z W T) (a b : ℂ) :
    Pair f z (fun t => a * U t + b * W t) (fun t => a * V t + b * T t) := by
  refine ⟨(continuousOn_const.mul p.cu).add (continuousOn_const.mul q.cu),
    (continuousOn_const.mul p.cv).add (continuousOn_const.mul q.cv), ?_, ?_⟩
  · intro t ht
    apply (((p.du _ ht).const_mul a).fun_add ((q.du _ ht).const_mul b)).congr_deriv
    ring
  · intro t ht
    apply (((p.dv _ ht).const_mul a).fun_add ((q.dv _ ht).const_mul b)).congr_deriv
    ring

theorem reflected (hf : Regular f) (z : ℂ) :
    Pair f z (eval f false (-z)) (fun t => -eval f true (-z) t) := by
  have p := column_pair hf (-z)
  refine ⟨p.cu, p.cv.neg, ?_, ?_⟩
  · intro t ht
    exact (p.du t ht).congr_deriv (by ring)
  · intro t ht
    exact (p.dv t ht).fun_neg.congr_deriv (by ring)

theorem agree (hf : Regular f) (hx : 0 ≤ x) (hC : 0 ≤ C) (hs : S.Finite)
    (control : Controlled f x C S) (p : Pair f z U V) (q : Pair f z W T)
    (h₁ : U 0 = W 0) (h₂ : V 0 = T 0) : U x = W x := by
  have h := energy hf hx hC hs control (combine p q 1 (-1))
  simp [h₁, h₂] at h
  by_contra hn
  rw [← sub_eq_add_neg] at h
  exact h.not_gt (mul_pos (hf.pos x hx) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2))

/-- The measured logarithmic slope selects a linear combination of the
two columns. Energy uniqueness applies also at the observation sphere. -/
theorem match_decaying (hf : Regular f) (hx : 0 ≤ x) (hC : 0 ≤ C) (hs : S.Finite)
    (control : Controlled f x C S) {k : ℝ} (hk : 0 < k) {Y P : ℝ → ℝ}
    (hy : WeylSolution.Decaying f (k ^ 2) Y P) :
    (eval f false k x + eval f false (-(k : ℂ)) x) / 2 -
      ((-P 0 / Y 0 / k : ℝ) : ℂ) * ((eval f false k x - eval f false (-(k : ℂ)) x) / 2) =
      ((Y x / Y 0 : ℝ) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hy0 := (hy.pos 0 le_rfl).ne'
  let m := ((-P 0 / Y 0 / k : ℝ) : ℂ)
  have p := combine (column_pair hf (k : ℂ)) (reflected hf (k : ℂ))
    ((1 - m) / 2) ((1 + m) / 2)
  have q : Pair f (k : ℂ) (fun t => ((Y t / Y 0 : ℝ) : ℂ))
      (fun t => ((P t / Y 0 / k : ℝ) : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.comp_continuousOn (hy.contY.div_const _),
      Complex.continuous_ofReal.comp_continuousOn ((hy.contP.div_const _).div_const _), ?_, ?_⟩
    · intro t ht
      apply ((hy.dY t ht).div_const (Y 0)).ofReal_comp.congr_deriv
      push_cast
      field_simp
    · intro t ht
      apply (((hy.dP t ht).div_const (Y 0)).div_const k).ofReal_comp.congr_deriv
      push_cast
      field_simp
  have eq := agree hf hx hC hs control p q
    (by rw [TransferSeries.initial hf, TransferSeries.initial hf, div_self hy0, Complex.ofReal_one]; ring)
    (by rw [TransferSeries.initial hf, TransferSeries.initial hf]; unfold m; push_cast; ring)
  rw [← eq]
  unfold m
  ring

/-- Both normalized columns are obtained from the same Volterra series.
The energy bound gives the exact optical exponent for every complex
frequency, and the regular solution supplies the cancellation for k > 0. -/
theorem forward (hf : Regular f) (hl : LocalControl f) : Forward f := by
  intro x hx
  obtain ⟨C, S, hC, hs, hc⟩ := hl x hx
  obtain ⟨K, hK, hb⟩ := column_bound hf hx hC hs hc
  obtain ⟨D, _, hd⟩ := decay_bound hf hx hC hs hc
  let F := fun z => eval f false z x
  have hol : Differentiable ℂ F := entire hf false hx
  have hol' : Differentiable ℂ (fun z => F (-z)) := hol.comp differentiable_id.neg
  have h0 : F 0 = 1 := spectral_zero hf false hx
  have df : HasDerivAt F (x : ℂ) 0 := spectral_deriv hf hx
  have dg : HasDerivAt (fun z => F (-z)) (-(x : ℂ)) 0 := by
    simpa [Function.comp_def] using (show HasDerivAt F (x : ℂ) (-(0 : ℂ)) by simpa using df).comp
      0 (hasDerivAt_id' (0 : ℂ)).fun_neg
  have bounds : ∀ z : ℂ, ‖F z‖ + ‖F (-z)‖ ≤ 2 * (max K D * Real.exp (|z.re| * depth f x)) := by
    intro w
    have le := mul_le_mul_of_nonneg_right (le_max_left K D)
      (Real.exp_pos (|w.re| * depth f x)).le
    rw [two_mul]
    have hn := hb (-w)
    rw [Complex.neg_re, abs_neg] at hn
    exact add_le_add ((hb w).trans le) (hn.trans le)
  refine ⟨⟨fun z => (F z + F (-z)) / 2, fun z => (F z - F (-z)) / 2,
    (hol.add hol').div_const _, (hol.sub hol').div_const _, ?_, ?_, ?_, ?_, ?_,
    max K D, hK.trans_le (le_max_left _ _), ?_, ?_, ?_⟩⟩
  · norm_num [h0]
  · simp
  · apply ((df.fun_sub dg).div_const 2).congr_deriv
    ring
  · intro w
    rw [neg_neg, add_comm]
  · intro w
    rw [neg_neg]
    ring
  · intro w
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ 2]
    exact (norm_add_le _ _).trans (bounds w)
  · intro w
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ 2]
    exact (norm_sub_le _ _).trans (bounds w)
  intro k hk Y P hy
  unfold F
  rw [match_decaying hf hx hC hs hc hk hy, Complex.norm_real,
    Real.norm_of_nonneg (div_pos (hy.pos x hx) (hy.pos 0 le_rfl)).le]
  exact (hd k hk Y P hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- Inverse uniqueness for all regular strings whose logarithmic
derivatives are locally bounded off finitely many interfaces. -/
theorem inverse {g ψ : ℝ → ℝ} (hf : Regular f) (hg : Regular g)
    (cf : LocalControl f) (cg : LocalControl g) (rf : Response f ψ) (rg : Response g ψ) :
    EqOn f g (Ici 0) :=
  InverseContinuum.injective hf hg (forward hf cf) (forward hg cg) rf rg

end StellarReconstruction.TransferEnergy
