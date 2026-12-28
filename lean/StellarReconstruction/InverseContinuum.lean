import StellarReconstruction.InverseColumns
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A spectral mapping argument for oscillatory string differences. Each
hypothesis about the transfer columns concerns one string at a time.
The two observation points are compared at equal optical depth. -/

noncomputable section
namespace StellarReconstruction.InverseContinuum

open Set Filter Topology Asymptotics Inverse WeylSolution Depth

/-- An entire function of exponential type, bounded on both coordinate
axes, is constant. The same growth bound suffices in all quadrants. -/
theorem axes_constant {F : ℂ → ℂ} {M t : ℝ} (h : Differentiable ℂ F)
    (growth : ∀ z, ‖F z‖ ≤ M * Real.exp (t * ‖z‖))
    (hre : ∀ x : ℝ, ‖F x‖ ≤ M) (him : ∀ x : ℝ, ‖F (x * Complex.I)‖ ≤ M) :
    ∀ z, F z = F 0 := by
  have g : ∀ l : Filter ℂ, ∃ c : ℝ, c < 2 ∧ ∃ B : ℝ,
      F =O[l] fun z => Real.exp (B * ‖z‖ ^ c) := by
    intro l
    refine ⟨1, by norm_num, t, isBigO_iff.mpr ⟨M, Eventually.of_forall fun z => ?_⟩⟩
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact growth z
  have hb : Bornology.IsBounded (range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    rcases le_total 0 z.re with hp | hn <;> rcases le_total 0 z.im with hi | hj
    · exact PhragmenLindelof.quadrant_I h.diffContOnCl (g _)
        (fun x _ => hre x) (fun x _ => him x) hp hi
    · exact PhragmenLindelof.quadrant_IV h.diffContOnCl (g _)
        (fun x _ => hre x) (fun x _ => him x) hp hj
    · exact PhragmenLindelof.quadrant_II h.diffContOnCl (g _)
        (fun x _ => hre x) (fun x _ => him x) hn hi
    · exact PhragmenLindelof.quadrant_III h.diffContOnCl (g _)
        (fun x _ => hre x) (fun x _ => him x) hn hj
  exact fun z => h.apply_eq_apply_of_bounded hb z 0

variable {f g ψ : ℝ → ℝ} {x y : ℝ} (a : Columns f x) (b : Columns g y)

def determinant (z : ℂ) := a.A z * b.B z - a.B z * b.A z

theorem growth (eq : depth f x = depth g y) (z : ℂ) :
    ‖determinant a b z‖ ≤ 2 * a.K * b.K * Real.exp ((2 * depth g y) * |z.re|) := by
  have e : (2 * depth g y) * |z.re| =
      |z.re| * depth g y + |z.re| * depth g y := by ring
  have h₁ := mul_le_mul (a.boundA z) (b.boundB z) (norm_nonneg _)
    (mul_pos a.pos (Real.exp_pos _)).le
  have h₂ := mul_le_mul (a.boundB z) (b.boundA z) (norm_nonneg _)
    (mul_pos a.pos (Real.exp_pos _)).le
  unfold determinant
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, e, Real.exp_add]
  rw [eq] at h₁ h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Equal response cancels the growing columns on the real axis. -/
theorem on_positive (rf : Response f ψ) (rg : Response g ψ)
    (eq : depth f x = depth g y) {k : ℝ} (hk : 0 < k) :
    ‖determinant a b k‖ ≤ 2 * a.K * b.K := by
  obtain ⟨Y, P, hy, ey⟩ := rf (k^2) (sq_pos_of_pos hk)
  obtain ⟨Z, Q, hz, ez⟩ := rg (k^2) (sq_pos_of_pos hk)
  have hu := a.boundY k hk Y P hy
  have hv := b.boundY k hk Z Q hz
  rw [ey, eq] at hu
  rw [ez] at hv
  have ha := a.boundB k
  have hb := b.boundB k
  rw [Complex.ofReal_re, abs_of_pos hk, eq] at ha
  rw [Complex.ofReal_re, abs_of_pos hk] at hb
  let w := ((ψ (k ^ 2) / k : ℝ) : ℂ)
  have e : determinant a b k = (a.A k - w * a.B k) * b.B k -
      a.B k * (b.A k - w * b.B k) := by unfold determinant; ring
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul hu hb (norm_nonneg _) (mul_pos a.pos (Real.exp_pos _)).le
  have h₂ := mul_le_mul ha hv (norm_nonneg _) (mul_pos a.pos (Real.exp_pos _)).le
  apply (add_le_add h₁ h₂).trans_eq
  have h : Real.exp (-k * depth g y) * Real.exp (k * depth g y) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  linear_combination 2 * a.K * b.K * h

include a b in
/-- At equal optical depth the two string coordinates coincide. Indeed,
the derivative of the entire determinant at zero is their difference. -/
theorem same_coordinate (rf : Response f ψ) (rg : Response g ψ)
    (eq : depth f x = depth g y) (ht : 0 ≤ depth g y) : x = y := by
  have ha := a.pos
  have hb := b.pos
  have hm : 0 < 2 * a.K * b.K := by positivity
  have h : Differentiable ℂ (determinant a b) :=
    (a.entireA.mul b.entireB).sub (a.entireB.mul b.entireA)
  have h₀ : ∀ z, determinant a b z = determinant a b 0 := by
    refine axes_constant h (M := 2 * a.K * b.K) (t := 2 * depth g y) ?_ ?_ ?_
    · intro z
      refine (growth a b eq z).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))
    · intro t
      rcases lt_trichotomy t 0 with hn | rfl | hp
      · have ht' := on_positive a b rf rg eq (neg_pos.mpr hn)
        rw [Complex.ofReal_neg, determinant, a.evenA, a.oddB, b.evenA, b.oddB,
          mul_neg, neg_mul, neg_sub_neg, norm_sub_rev] at ht'
        exact ht'
      · simpa only [Complex.ofReal_zero, determinant, a.zeroB, b.zeroB,
          zero_mul, mul_zero, sub_zero, norm_zero] using hm.le
      exact on_positive a b rf rg eq hp
    · intro t
      simpa using growth a b eq (t * Complex.I)
  have hd : HasDerivAt (determinant a b) ((y : ℂ) - (x : ℂ)) 0 := by
    refine (((a.entireA 0).hasDerivAt.fun_mul b.derivB).fun_sub
      (a.derivB.fun_mul (b.entireA 0).hasDerivAt)).congr_deriv ?_
    rw [a.zeroA, b.zeroA, a.zeroB, b.zeroB]
    ring
  have hz : HasDerivAt (determinant a b) 0 0 := by
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall h₀)
  exact Complex.ofReal_injective (sub_eq_zero.mp (hd.unique hz)).symm

/-- No ordering or analyticity of the density difference occurs here.
The two forward estimates are local on each finite interval. -/
theorem injective (hf : Regular f) (hg : Regular g) (a : Forward f) (b : Forward g)
    (rf : Response f ψ) (rg : Response g ψ) : EqOn f g (Ici 0) := by
  obtain ⟨η, e⟩ := DepthChart.center_chart hg.cont hg.pos hg.center
  have he : EqOn (depth f) (depth g) (Ici 0) := by
    intro x hx
    have ht : 0 ≤ depth f x := by
      have hm := (depth_increasing hf.cont hf.pos).monotoneOn (mem_Ici.mpr le_rfl) hx hx
      simpa only [depth, intervalIntegral.integral_same] using hm
    let y := η (depth f x)
    have h₁ : 0 ≤ y := e.nonneg ht
    have h₂ : depth g y = depth f x := e.inverse _ ht
    obtain ⟨u⟩ := a x hx
    obtain ⟨v⟩ := b y h₁
    exact h₂.symm.trans (congrArg (depth g)
      (same_coordinate u v rf rg h₂.symm (ht.trans_eq h₂.symm)).symm)
  have he' := IntegralInverse.primitive_injective hf.cont.sqrt hg.cont.sqrt he
  intro t ht
  exact (Real.sqrt_inj (hf.pos t ht).le (hg.pos t ht).le).mp (he' ht)

/-- The regular center asymptotic gives a global upper bound. -/
theorem bounded (hf : Regular f) : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 ≤ t → f t ≤ D := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((hf.center.eventually_lt_const (by norm_num : (1 : ℝ)/9 < 1)).and (eventually_ge_atTop 1))
  have hb' : 0 ≤ b := zero_le_one.trans (hb b le_rfl).2
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb')
    (hf.cont.mono Icc_subset_Ici_self)
  refine ⟨max (f x) 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro t ht
  rcases le_total t b with h | h
  · exact (hm (show t ∈ Icc 0 b from ⟨ht, h⟩)).trans (le_max_left _ _)
  have he := hb t h
  have he' : 1 ≤ t ^ 2 := one_le_pow₀ he.2
  have hl := mul_le_mul_of_nonneg_right he' (hf.pos t ht).le
  rw [one_mul] at hl
  exact (hl.trans he.1.le).trans (le_max_right _ _)

/-- The initial logarithmic slope divided by frequency is bounded
independently of frequency, including arbitrarily small frequencies. -/
theorem initial {Y P : ℝ → ℝ} {D k : ℝ} (hf : Regular f) (hk : 0 < k)
    (hy : Decaying f (k ^ 2) Y P) (hD : ∀ t, 0 ≤ t → f t ≤ D) :
    -P 0 / k ≤ (1 + D) * Y 0 := by
  have hp : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := (hy.contP 0 (mem_Ici.mpr le_rfl)).mono
    Ioi_subset_Ici_self
  have ht : Tendsto Y (𝓝[>] 0) (𝓝 (Y 0)) := (hy.contY 0 (mem_Ici.mpr le_rfl)).mono
    Ioi_subset_Ici_self
  refine le_of_tendsto_of_tendsto (hp.neg.div_const k) (ht.const_mul (1 + D)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have e := InitialInterval.slope_upper hf (sq_pos_of_pos hk) hy (show 0 < b from hb)
    (inv_pos.mpr hk) (C := D) (fun u hu => hD u ((show 0 < b from hb).le.trans hu.1))
  rw [div_le_iff₀ hk]
  exact e.trans_eq (by field_simp)

/-- Weighted inward energy of one positive decaying solution. The
cancellation of the k² terms uses the exact optical coordinate. -/
theorem weighted {C k : ℝ} {S : Set ℝ} {Y P : ℝ → ℝ}
    (hf : Regular f) (hC : 0 ≤ C) (hs : S.Finite) (h : Controlled f x C S)
    (hk : 0 < k) (hy : Decaying f (k ^ 2) Y P) :
    AntitoneOn (fun t => Real.exp (k * depth f t - C * t) *
      (Y t * Real.sqrt (f t) - P t / k)) (Icc 0 x) := by
  have hc : ContinuousOn (depth f) (Ici 0) := IntegralInverse.primitive_cont hf.cont.sqrt
  apply piecewise hs
  · exact ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.fun_mul hc).fun_sub
      (continuousOn_const.fun_mul continuousOn_id))).fun_mul
      ((hy.contY.fun_mul hf.cont.sqrt).fun_sub (hy.contP.div_const k))).mono Icc_subset_Ici_self
  intro t ht hn
  obtain ⟨d, dd, bd⟩ := h t ht hn
  have hf' := hf.pos t ht.1.le
  have ht' := Real.sqrt_pos.mpr hf'
  have dh : HasDerivAt (depth f) (Real.sqrt (f t)) t :=
    IntegralInverse.primitive_deriv hf.cont.sqrt ht.1
  have he := ((dh.const_mul k).fun_sub ((hasDerivAt_id' t).const_mul C)).exp
  have hz := ((hy.dY t ht.1).fun_mul (dd.sqrt hf'.ne')).fun_sub ((hy.dP t ht.1).div_const k)
  refine ⟨Real.exp (k * depth f t - C * t) *
      (Y t * (d / (2 * Real.sqrt (f t)) - C * Real.sqrt (f t)) + C * P t / k), ?_, ?_⟩
  · apply (he.fun_mul hz).congr_deriv
    field_simp
    ring_nf
    rw [Real.sq_sqrt hf'.le, show Real.sqrt (f t) ^ 3 = f t * Real.sqrt (f t) by
      rw [pow_succ, Real.sq_sqrt hf'.le]]
    ring
  · have hi : d / (2 * Real.sqrt (f t)) ≤ C * Real.sqrt (f t) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [le_abs_self d, bd, mul_nonneg hC hf'.le,
        congrArg (fun r => C * r) (Real.sq_sqrt hf'.le)]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hy.pos t ht.1.le).le (sub_nonpos.mpr hi))
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC
        (derivative_neg hf.pos (sq_pos_of_pos hk) hy ht.1.le).le) hk.le))

/-- Only the forward equation and local control of f are used for the
exponential upper estimate. There is no analyticity assumption on f. -/
theorem decay_bound {C : ℝ} {S : Set ℝ}
    (hf : Regular f) (hx : 0 ≤ x) (hC : 0 ≤ C) (hs : S.Finite) (h : Controlled f x C S) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → ∀ Y P, Decaying f (k ^ 2) Y P →
      Y x / Y 0 ≤ K * Real.exp (-k * depth f x) := by
  obtain ⟨D, hd, hD⟩ := bounded hf
  have hr := Real.sqrt_pos.mpr (hf.pos x hx)
  let A := Real.sqrt (f 0) + (1 + D)
  have hp : 0 < A := by unfold A; positivity
  refine ⟨A * Real.exp (C * x) / Real.sqrt (f x), by positivity, ?_⟩
  intro k hk Y P hy
  have hl := weighted hf hC hs h hk hy (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have he : depth f 0 = 0 := by simp [depth]
  simp only [he, mul_zero, sub_zero, Real.exp_zero, one_mul] at hl
  have h₁ : Real.exp (k * depth f x - C * x) * (Y x * Real.sqrt (f x)) ≤ A * Y 0 := by
    have hneg := div_nonpos_of_nonpos_of_nonneg
      (derivative_neg hf.pos (sq_pos_of_pos hk) hy hx).le hk.le
    have hu := initial hf hk hy hD
    rw [neg_div] at hu
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (hl.trans ?_)
    · linarith only [hneg]
    unfold A
    linarith only [hu]
  rw [Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)] at h₁
  have hp' := hy.pos 0 le_rfl
  rw [neg_mul, Real.exp_neg]
  field_simp
  linarith only [h₁]

open PhysicalRecovery BackgroundFlow

variable {a₀ M r : ℝ} (p : Star a₀ M r)

/-- Local boundedness of 4πr²ε on the smooth phases. Values at density
steps are irrelevant. This is the boundedness in the stellar hypotheses. -/
def BoundedEnergy : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∃ D : ℝ, ∀ t ∈ Icc 0 b, t ∉ p.S → |p.E t| ≤ D

def drift (t : ℝ) :=
  (6 * (p.x.h t + p.x.v t) * p.x.v t ^ 2 -
    12 * p.x.r t ^ 2 * (4 * Real.pi * p.x.p t + a₀) * p.x.v t) / (p.x.r t * p.x.N t)

def coupling (t : ℝ) := -4 * p.x.v t / (p.x.r t * p.x.N t)

/-- The logarithmic string rate is affine in the energy density. -/
theorem density_rate {z : ℝ} (hz : 0 < z) (hn : p.τ z ∉ p.S) :
    HasDerivAt (string p)
      ((drift p (p.τ z) + coupling p (p.τ z) * p.E (p.τ z)) * string p z) z := by
  have ht := p.coordinate.nonneg z hz.le
  have dr := p.phases.dr _ ht hn
  have dN := p.phases.dN _ ht hn
  have dv := p.phases.dv _ ht hn
  have hr := p.phases.radius _ ht
  have hN := p.phases.lapse _ ht
  have dd := (dv.fun_pow 4).fun_div ((dr.fun_mul dN).fun_pow 2)
    (pow_pos (mul_pos hr hN) 2).ne'
  apply (dd.comp z (p.coordinate.rate z hz)).congr_deriv
  unfold string density drift coupling source
  norm_num
  field_simp
  ring

theorem coordinate_increasing : StrictMonoOn p.τ (Ici 0) := by
  have h := (reduced p).regular
  intro u hu v hv huv
  rw [← coordinate_eq p.phases p.coordinate u hu, ← coordinate_eq p.phases p.coordinate v hv]
  exact depth_increasing h.cont h.pos hu hv huv

theorem controlled_star (hE : BoundedEnergy p) : LocalControl (string p) := by
  intro x hx
  let T := Ici 0 ∩ p.τ ⁻¹' p.S
  have hm := coordinate_increasing p
  have hf : T.Finite := p.phases.interfaces.of_injOn (f := p.τ) (fun _ hz => hz.2)
    (hm.injOn.mono inter_subset_left)
  have he := p.coordinate.nonneg x hx
  obtain ⟨D, hD⟩ := hE (p.τ x) he
  have cv := slope_cont p.phases
  have cr := p.phases.cr
  have cp := p.phases.cp
  have ch := metric_cont p.phases
  have cn := p.phases.cN
  have h₀ : ∀ t ∈ Ici (0 : ℝ), p.x.r t * p.x.N t ≠ 0 :=
    fun t ht => (mul_pos (p.phases.radius t ht) (p.phases.lapse t ht)).ne'
  have ca : ContinuousOn (drift p) (Ici 0) :=
    (((continuousOn_const.mul (ch.add cv)).mul (cv.pow 2)).sub
      (((continuousOn_const.mul (cr.pow 2)).mul
        ((continuousOn_const.mul cp).add continuousOn_const)).mul cv)).div (cr.mul cn) h₀
  have cb : ContinuousOn (coupling p) (Ici 0) :=
    (continuousOn_const.mul cv).div (cr.mul cn) h₀
  let G := fun t => |drift p t| + |coupling p t| * |D|
  have cg : ContinuousOn G (Ici 0) := ca.abs.add (cb.abs.mul continuousOn_const)
  obtain ⟨b, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he)
    (cg.mono Icc_subset_Ici_self)
  refine ⟨G b, T, by unfold G; positivity, hf, ?_⟩
  intro z hz hn
  have ht : p.τ z ∈ Icc 0 (p.τ x) :=
    ⟨p.coordinate.nonneg z hz.1.le, hm.monotoneOn hz.1.le hx hz.2.le⟩
  have hs : p.τ z ∉ p.S := fun h => hn ⟨hz.1.le, h⟩
  refine ⟨_, density_rate p hz.1 hs, ?_⟩
  have hp := (reduced p).regular.pos z hz.1.le
  rw [abs_mul, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((hD _ ht hs).trans (le_abs_self _)) (abs_nonneg _))).trans (hmax ht)

end StellarReconstruction.InverseContinuum
