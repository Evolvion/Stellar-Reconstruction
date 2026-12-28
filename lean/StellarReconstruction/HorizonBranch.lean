import StellarReconstruction.Horizon
import StellarReconstruction.Volterra
import StellarReconstruction.ExteriorOrder

/-! Section VI A. With x = r − r₊, the regular branch satisfies
X' = x A Π, Π' = B X/x² for continuous positive A and B. Iterating
the flux equation with X/x² written as an average avoids a singular
kernel at the lower endpoint. This constructs the branch at fixed mass. -/

noncomputable section
namespace StellarReconstruction.HorizonBranch

open MeasureTheory Set Topology Filter

def avg (A P : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..1, t * (A (x*t) * P (x*t))

def term (A B : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => ∫ t in (0 : ℝ)..x, B t * avg A (term A B n) t

def flux (A B : ℝ → ℝ) (x : ℝ) := ∑' n, term A B n x

variable {A B P : ℝ → ℝ} {M R x : ℝ}

theorem avg_cont (ca : Continuous A) (cp : Continuous P) : Continuous (avg A P) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  unfold Function.uncurry
  fun_prop

theorem term_cont (ca : Continuous A) (cb : Continuous B) (n : ℕ) :
    Continuous (term A B n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [term]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun _ t => B t * avg A (term A B n) t) _ continuous_id
    exact (cb.mul (avg_cont ca ih)).comp continuous_snd

theorem avg_zero (A P : ℝ → ℝ) : avg A P 0 = A 0 * P 0 / 2 := by
  have he : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by norm_num
  simp only [avg, zero_mul, intervalIntegral.integral_mul_const, he]
  ring

theorem avg_integral (A P : ℝ → ℝ) (hx : 0 < x) :
    x ^ 2 * avg A P x = ∫ t in (0 : ℝ)..x, t * (A t * P t) := by
  have ht := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun t => t * (A t * P t)) hx.ne'
  simp only [mul_zero, mul_one, mul_assoc, intervalIntegral.integral_const_mul,
    smul_eq_mul] at ht
  unfold avg
  rw [sq, mul_assoc, ht, mul_inv_cancel_left₀ hx.ne']

theorem avg_nonneg (pa : ∀ t, 0 ≤ t → 0 < A t) (pp : ∀ t, 0 ≤ t → 0 ≤ P t)
    (hx : 0 ≤ x) : 0 ≤ avg A P x := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have h := mul_nonneg hx ht.1
  exact mul_nonneg ht.1 (mul_nonneg (pa _ h).le (pp _ h))

theorem term_nonneg (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t)
    (n : ℕ) (hx : 0 ≤ x) : 0 ≤ term A B n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [term]
    exact intervalIntegral.integral_nonneg hx (fun t ht =>
      mul_nonneg (pb t ht.1).le (avg_nonneg pa (fun _ hz => ih hz) ht.1))

def bound (M : ℝ) (n : ℕ) (x : ℝ) := (1/2 : ℝ)^n * Real.exp (2 * M^2 * x)

theorem bound_mono (M : ℝ) (n : ℕ) : Monotone (bound M n) := by
  intro u v huv
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left huv (by positivity))) (by positivity)

theorem upper (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t)
    (hm : 1 ≤ M) (ha : ∀ t ∈ Icc 0 R, A t ≤ M) (hb : ∀ t ∈ Icc 0 R, B t ≤ M)
    (n : ℕ) (hx : x ∈ Icc 0 R) : term A B n x ≤ bound M n x ∧
    avg A (term A B n) x ≤ M * bound M n x := by
  have pm := zero_le_one.trans hm
  have h (k : ℕ) (y : ℝ) (hy : y ∈ Icc 0 R)
      (ih : ∀ z, z ∈ Icc 0 y → term A B k z ≤ bound M k z) :
      avg A (term A B k) y ≤ M * bound M k y := by
    have hc := term_cont ca cb k
    have c : Continuous (fun t => t * (A (y * t) * term A B k (y * t))) := by fun_prop
    have le := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => M * bound M k y)
      zero_le_one (c.intervalIntegrable _ _) intervalIntegrable_const
    refine le_trans (le ?_) (by simp)
    intro t ht
    have he : y * t ∈ Icc 0 y := ⟨mul_nonneg hy.1 ht.1, mul_le_of_le_one_right hy.1 ht.2⟩
    have hn := term_nonneg pa pb k he.1
    refine (mul_le_of_le_one_left (mul_nonneg (pa _ he.1).le hn) ht.2).trans ?_
    exact mul_le_mul (ha _ ⟨he.1, he.2.trans hy.2⟩)
      ((ih _ he).trans (bound_mono M k he.2)) hn pm
  induction n generalizing x with
  | zero =>
    have h0 (t : ℝ) (ht : 0 ≤ t) : term A B 0 t ≤ bound M 0 t := by
      rw [term, bound, pow_zero, one_mul, Real.one_le_exp_iff]
      exact mul_nonneg (by positivity) ht
    exact ⟨h0 x hx.1, h 0 x hx (fun z hz => h0 z hz.1)⟩
  | succ n ih =>
    have h1 (y : ℝ) (hy : y ∈ Icc 0 R) : term A B (n+1) y ≤ bound M (n+1) y := by
      rw [term]
      refine le_trans ?_ (Volterra.integrate_bound n (M ^ 2) y)
      have hc := cb.mul (avg_cont ca (term_cont ca cb n))
      refine intervalIntegral.integral_mono_on hy.1 (hc.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro t ht
      have ht' : t ∈ Icc 0 R := ⟨ht.1, ht.2.trans hy.2⟩
      change B t * avg A (term A B n) t ≤ M ^ 2 * bound M n t
      rw [sq, mul_assoc]
      exact mul_le_mul (hb _ ht') (ih ht').2
        (avg_nonneg pa (fun _ hz => term_nonneg pa pb _ hz) ht.1) pm
    exact ⟨h1 x hx, h _ x hx (fun z hz => h1 z ⟨hz.1,hz.2.trans hx.2⟩)⟩

theorem majorant (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t) (R : ℝ) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ n t, t ∈ Icc 0 R →
      ‖term A B n t‖ ≤ C n ∧ ‖B t * avg A (term A B n) t‖ ≤ C n ∧
      ∀ u ∈ Icc 0 1, ‖u * (A t * term A B n t)‖ ≤ C n := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (ca.continuousOn : ContinuousOn A (Icc 0 R))
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image
    (cb.continuousOn : ContinuousOn B (Icc 0 R))
  let M := max 1 (max K L)
  have hm : 1 ≤ M := le_max_left _ _
  have pm := zero_le_one.trans hm
  have ha : ∀ t ∈ Icc 0 R, A t ≤ M := fun t ht =>
    (hK (mem_image_of_mem A ht)).trans ((le_max_left K L).trans (le_max_right _ _))
  have hb : ∀ t ∈ Icc 0 R, B t ≤ M := fun t ht =>
    (hL (mem_image_of_mem B ht)).trans ((le_max_right K L).trans (le_max_right _ _))
  have hs : Summable (fun n => bound M n R) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_right _
  refine ⟨_, (hs.mul_left M).mul_left M, ?_⟩
  intro n t ht
  obtain ⟨ht1, ht2⟩ := upper ca cb pa pb hm ha hb n ht
  have hi := bound_mono M n ht.2
  have hc : 0 ≤ bound M n R := by unfold bound; positivity
  have hm1 := le_mul_of_one_le_left hc hm
  have hm2 := le_mul_of_one_le_left (mul_nonneg pm hc) hm
  have hn := term_nonneg pa pb n ht.1
  have hp := avg_nonneg pa (fun t hz => term_nonneg pa pb n hz) ht.1
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (mul_nonneg (pb _ ht.1).le hp)]
  refine ⟨ht1.trans (hi.trans (hm1.trans hm2)), mul_le_mul (hb _ ht)
    (ht2.trans (mul_le_mul_of_nonneg_left hi pm)) hp pm, ?_⟩
  intro u hu
  have hnn := mul_nonneg (pa _ ht.1).le hn
  rw [Real.norm_of_nonneg (mul_nonneg hu.1 hnn)]
  exact (mul_le_of_le_one_left hnn hu.2).trans
    ((mul_le_mul (ha _ ht) (ht1.trans hi) hn pm).trans hm2)

theorem summable (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t) (hx : 0 ≤ x) :
    Summable (fun n => term A B n x) := by
  obtain ⟨_, hs, hm⟩ := majorant ca cb pa pb x
  exact Summable.of_norm_bounded hs fun n => (hm n x (right_mem_Icc.mpr hx)).1

theorem flux_cont (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t) :
    ContinuousOn (flux A B) (Ici 0) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  obtain ⟨R, hxR⟩ := exists_gt x
  obtain ⟨_, hs, hm⟩ := majorant ca cb pa pb R
  refine ⟨Iio R, isOpen_Iio, hxR, ?_⟩
  have h : ContinuousOn (flux A B) (Icc 0 R) :=
    continuousOn_tsum (fun n => (term_cont ca cb n).continuousOn) hs (fun n t ht => (hm n t ht).1)
  exact h.mono (fun _ ht => ⟨ht.1, le_of_lt ht.2⟩)

theorem avg_sum (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t) (hx : 0 ≤ x) :
    HasSum (fun n => avg A (term A B n) x) (avg A (flux A B) x) := by
  obtain ⟨C, hs, hm⟩ := majorant ca cb pa pb x
  have sub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have ht (t : ℝ) (h : t ∈ uIoc (0 : ℝ) 1) : x * t ∈ Icc 0 x :=
    ⟨mul_nonneg hx (sub h).1, mul_le_of_le_one_right hx (sub h).2⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n t => t * (A (x*t) * term A B n (x*t))) (fun n _ => C n)
    (fun n => ?_) (fun n => .of_forall fun t h => (hm n (x*t) (ht t h)).2.2 t (sub h))
    (.of_forall fun _ _ => hs) intervalIntegrable_const
    (.of_forall fun t h => (((summable ca cb pa pb (ht t h).1).hasSum).mul_left _).mul_left _)
  have hc := term_cont ca cb n
  exact Continuous.aestronglyMeasurable (by fun_prop)

theorem flux_eq (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t) (hx : 0 ≤ x) :
    flux A B x = 1 + ∫ t in (0 : ℝ)..x, B t * avg A (flux A B) t := by
  obtain ⟨C, hs, hm⟩ := majorant ca cb pa pb x
  have sub : uIoc 0 x ⊆ Icc 0 x := by rw [uIoc_of_le hx]; exact Ioc_subset_Icc_self
  have h : HasSum (fun n => term A B (n+1) x)
      (∫ t in (0 : ℝ)..x, B t * avg A (flux A B) t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n t => B t * avg A (term A B n) t) (fun n _ => C n)
      (fun n => ?_) (fun n => .of_forall fun t ht => (hm n t (sub ht)).2.1)
      (.of_forall fun _ _ => hs) intervalIntegrable_const
      (.of_forall fun t ht => (avg_sum ca cb pa pb (sub ht).1).mul_left _)
    exact (cb.mul (avg_cont ca (term_cont ca cb n))).aestronglyMeasurable
  unfold flux
  rw [(summable ca cb pa pb hx).tsum_eq_zero_add, h.tsum_eq]
  rfl

theorem avg_contOn (ca : Continuous A) (cp : ContinuousOn P (Ici 0)) :
    ContinuousOn (avg A P) (Ici 0) := by
  have hc : Continuous (fun t => P (max t 0)) :=
    cp.comp_continuous (continuous_id.max continuous_const) (fun t => show 0 ≤ max t 0 from le_max_right _ _)
  refine (avg_cont ca hc).continuousOn.congr ?_
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [max_eq_left (mul_nonneg hx ht.1)]

theorem primitive_rate (cp : ContinuousOn P (Ici 0)) (hx : 0 < x) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, P t) (P x) x := by
  have sub : uIcc 0 x ⊆ Ici 0 := by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right (cp.mono sub).intervalIntegrable
    ((cp.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (cp.continuousAt (Ici_mem_nhds hx))

/-- The nonzero normalization Π(0) = 1 fixes the scale. -/
structure Regular (A B X P : ℝ → ℝ) : Prop where
  cx : ContinuousOn X (Ici 0)
  cp : ContinuousOn P (Ici 0)
  x0 : X 0 = 0
  p0 : P 0 = 1
  dx : ∀ t, 0 < t → HasDerivAt X (t * (A t * P t)) t
  dp : ∀ t, 0 < t → HasDerivAt P (B t * (X t / t^2)) t
  px : ∀ t, 0 < t → 0 < X t
  pp : ∀ t, 0 ≤ t → 0 < P t
  lead : Tendsto (fun t => X t / t^2) (𝓝[>] 0) (𝓝 (A 0 / 2))

theorem exists_regular (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t, 0 ≤ t → 0 < A t) (pb : ∀ t, 0 ≤ t → 0 < B t) :
    ∃ X P, Regular A B X P := by
  let P := flux A B
  let X := fun x => x^2 * avg A P x
  have cp : ContinuousOn P (Ici 0) := flux_cont ca cb pa pb
  have cc := avg_contOn ca cp
  have pp : ∀ t, 0 ≤ t → 0 < P t := by
    intro t ht
    apply lt_of_lt_of_le zero_lt_one
    exact (summable ca cb pa pb ht).le_tsum 0 fun n _ => term_nonneg pa pb n ht
  have p0 : P 0 = 1 := by
    simpa using flux_eq ca cb pa pb le_rfl
  have ci : ContinuousOn (fun t => t * (A t * P t)) (Ici 0) :=
    continuousOn_id.mul (ca.continuousOn.mul cp)
  refine ⟨X, P, (continuousOn_id.pow 2).mul cc, cp, by simp [X], p0, ?_, ?_, ?_, pp, ?_⟩
  · intro t ht
    apply (primitive_rate ci ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact avg_integral A P hu
  · intro t ht
    have d := primitive_rate (cb.continuousOn.mul cc) ht
    refine ((d.const_add 1).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [X, mul_div_cancel_left₀ _ (pow_pos ht 2).ne']
    filter_upwards [Ici_mem_nhds ht] with u hu
    exact flux_eq ca cb pa pb hu
  · intro t ht
    unfold X
    rw [avg_integral A P ht]
    exact intervalIntegral.integral_pos ht (ci.mono Icc_subset_Ici_self)
      (fun z hz => (mul_pos hz.1 (mul_pos (pa z hz.1.le) (pp z hz.1.le))).le)
      ⟨t, right_mem_Icc.mpr ht.le, mul_pos ht (mul_pos (pa t ht.le) (pp t ht.le))⟩
  have hl := ((cc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  rw [avg_zero, p0, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mul_div_cancel_left₀ _ (pow_pos ht 2).ne').symm

open ExteriorOrder RadiusLaws

variable {a s k r : ℝ}

/-- The clipping only extends the regular coefficients to negative x,
so the Picard integrands have continuous representatives everywhere. -/
def radius (s x : ℝ) := s + max x 0

def factor (a s x : ℝ) :=
  (1 + a * ((radius s x)^2 + s * radius s x + s^2)) / radius s x

def lapse (M a s x : ℝ) := M / radius s x + a * radius s x ^ 2

def first (M a s x : ℝ) := factor a s x / lapse M a s x ^ 2

def second (M a s k x : ℝ) := k * (lapse M a s x / (radius s x * factor a s x)) ^ 2

theorem horizon_exists (hM : 0 < M) (ha : 0 ≤ a) :
    ∃ s : ℝ, 0 < s ∧ 2 * M = s * (1 + a * s ^ 2) := by
  let f := fun t : ℝ => t * (1 + a * t ^ 2)
  have hc : Continuous f := by unfold f; fun_prop
  have hm : 2 * M ∈ Icc (f 0) (f (2 * M)) := by
    refine ⟨by simp [f]; linarith, le_mul_of_one_le_right (by positivity) ?_⟩
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by positivity) hc.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, he.symm⟩
  rintro rfl
  simp [f] at he
  linarith

theorem radius_pos (hs : 0 < s) (x : ℝ) : 0 < radius s x :=
  add_pos_of_pos_of_nonneg hs (le_max_right _ _)

theorem factor_pos (ha : 0 ≤ a) (hs : 0 < s) (x : ℝ) : 0 < factor a s x := by
  have hr := radius_pos hs x
  unfold factor
  positivity

theorem lapse_pos (hM : 0 < M) (ha : 0 ≤ a) (hs : 0 < s) (x : ℝ) :
    0 < lapse M a s x := by
  have hr := radius_pos hs x
  unfold lapse
  positivity

theorem radial (hr : s ≤ r) : radius s (r - s) = r := by
  rw [radius, max_eq_left (sub_nonneg.mpr hr), add_sub_cancel]

theorem factorization (hs : 0 < s) (he : 2 * M = s * (1 + a * s ^ 2)) (hr : s ≤ r) :
    q M a r = (r - s) * factor a s (r - s) := by
  have pr := hs.trans_le hr
  unfold q factor
  rw [radial hr, he]
  field_simp
  ring

theorem coefficients (hM : 0 < M) (ha : 0 ≤ a) (hs : 0 < s) (hk : 0 < k) :
    ∃ X P, Regular (first M a s) (second M a s k) X P := by
  have cr : Continuous (radius s) := by unfold radius; fun_prop
  have cf : Continuous (factor a s) := by
    unfold factor
    exact Continuous.div (by fun_prop) cr (fun x => (radius_pos hs x).ne')
  have cl : Continuous (lapse M a s) :=
    (continuous_const.div cr (fun x => (radius_pos hs x).ne')).add
      (continuous_const.mul (cr.pow 2))
  refine exists_regular (cf.div (cl.pow 2)
    (fun x => (pow_pos (lapse_pos hM ha hs x) 2).ne')) ?_ ?_ ?_
  · exact continuous_const.mul ((cl.div (cr.mul cf)
      (fun x => (mul_pos (radius_pos hs x) (factor_pos ha hs x)).ne')).pow 2)
  · intro x _
    exact div_pos (factor_pos ha hs x) (pow_pos (lapse_pos hM ha hs x) 2)
  intro x _
  exact mul_pos hk (pow_pos (div_pos (lapse_pos hM ha hs x)
    (mul_pos (radius_pos hs x) (factor_pos ha hs x))) 2)

theorem vacuum_rates (hM : 0 < M) (ha : 0 ≤ a) (hs : 0 < s)
    (he : 2 * M = s * (1 + a * s ^ 2)) (hr : s < r) (Y W k : ℝ) :
    (r - s) * (first M a s (r - s) * W) = W / adsV M a r ^ 2 ∧
    second M a s k (r - s) * (Y / (r - s)^2) =
      k * (adsV M a r / adsRho M a r)^2 * Y ∧
    adsRho M a r / adsV M a r ^ 3 =
      r * ((r - s) * factor a s (r - s)) ^ 2 / lapse M a s (r - s)^3 := by
  have hp := sub_pos.mpr hr
  have hf := factor_pos ha hs (r-s)
  have hl := lapse_pos hM ha hs (r-s)
  have pr := hs.trans hr
  have hq : 0 < q M a r := (factorization hs he hr.le).symm ▸ mul_pos hp hf
  have hsq := (Real.sq_sqrt hq.le).trans (factorization hs he hr.le)
  have hv : adsV M a r = lapse M a s (r-s) / Real.sqrt (q M a r) := by
    rw [adsV, lapse, radial hr.le]
  unfold first second adsRho
  rw [hv, radial hr.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, hsq]
    field_simp
  · rw [div_div, mul_left_comm (Real.sqrt (q M a r)), ← sq, hsq]
    field_simp
  · rw [div_pow, div_div_eq_mul_div, mul_assoc, ← pow_succ', show 3 + 1 = 2 * 2 from rfl,
      pow_mul, hsq]

variable {X : ℝ → ℝ}

theorem branch (hM : 0 < M) (ha : 0 ≤ a) (hs : 0 < s)
    (he : 2 * M = s * (1 + a * s ^ 2))
    (h : Regular (first M a s) (second M a s k) X P) (hR : s < R) :
    Branch (adsV M a) (adsRho M a) k R (fun t => X (t-s)) (fun t => P (t-s)) := by
  have sub : MapsTo (fun t => t-s) (Ici R) (Ici 0) := fun _ h' =>
    (sub_pos.mpr (hR.trans_le h')).le
  have cc : Continuous (fun t => t - s) := by fun_prop
  refine ⟨h.cx.comp cc.continuousOn sub, h.cp.comp cc.continuousOn sub,
    ?_, ?_, h.px _ (sub_pos.mpr hR), h.pp _ (sub_pos.mpr hR).le⟩
  · intro t ht
    have hh := hR.trans ht
    apply ((h.dx _ (sub_pos.mpr hh)).comp t ((hasDerivAt_id' t).sub_const s)).congr_deriv
    rw [mul_one]
    exact (vacuum_rates hM ha hs he hh 0 (P (t-s)) k).1
  intro t ht
  have hh := hR.trans ht
  apply ((h.dp _ (sub_pos.mpr hh)).comp t ((hasDerivAt_id' t).sub_const s)).congr_deriv
  rw [mul_one]
  exact (vacuum_rates hM ha hs he hh (X (t-s)) 0 k).2.1

/-- The factor 4 in the singular initial slope comes from the quadratic
zero of X and the simple zero of the metric, at every nonnegative a. -/
theorem leading (hM : 0 < M) (ha : 0 ≤ a) (hs : 0 < s)
    (he : 2 * M = s * (1 + a * s ^ 2))
    (h : Regular (first M a s) (second M a s k) X P) :
    Tendsto (fun x => adsRho M a (s+x) * P x / X x / adsV M a (s+x)^3)
      (𝓝[>] 0) (𝓝 4) := by
  have cr : Continuous (radius s) := by unfold radius; fun_prop
  have cf : Continuous (factor a s) := by
    unfold factor
    exact Continuous.div (by fun_prop) cr (fun x => (radius_pos hs x).ne')
  have cl : Continuous (lapse M a s) :=
    (continuous_const.div cr (fun x => (radius_pos hs x).ne')).add
      (continuous_const.mul (cr.pow 2))
  have hl := lapse_pos hM ha hs 0
  have hf := factor_pos ha hs 0
  have hx : 0 < first M a s 0 / 2 := by unfold first; positivity
  have cp := ((h.cp 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  rw [h.p0] at cp
  have hc : Tendsto (fun x => (s+x) * factor a s x ^ 2 * P x /
      (lapse M a s x ^ 3 * (X x / x ^ 2))) (𝓝[>] 0)
      (𝓝 ((s+0) * factor a s 0 ^ 2 * 1 /
        (lapse M a s 0 ^ 3 * (first M a s 0 / 2)))) :=
    ((((tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).mul
      ((cf.tendsto 0).pow 2 |>.mono_left nhdsWithin_le_nhds)).mul cp).div
      ((((cl.tendsto 0).pow 3).mono_left nhdsWithin_le_nhds).mul h.lead) (by positivity))
  have id : s * factor a s 0 = 2 * lapse M a s 0 := by
    simp only [factor, lapse, radius, max_self, add_zero]
    field_simp
    linear_combination -he
  have val : (s+0) * factor a s 0 ^ 2 * 1 /
      (lapse M a s 0 ^ 3 * (first M a s 0 / 2)) = 4 := by
    rw [add_zero, mul_one, first]
    field_simp
    linarith
  rw [val] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx'
  have ex := (vacuum_rates hM ha hs he (lt_add_of_pos_right _ hx') 0 0 k).2.2
  rw [add_sub_cancel_left] at ex
  have px := h.px x hx'
  have pl := lapse_pos hM ha hs x
  have hp : 0 < x := hx'
  rw [div_right_comm, mul_div_right_comm (adsRho M a (s+x)), ex]
  field_simp

/-- Existence in the physical exterior with unit horizon flux. The same
branch restricts to every reference sphere beyond the horizon. -/
theorem exists_vacuum (hM : 0 < M) (ha : 0 ≤ a) (hk : 0 < k) :
    ∃ (s : ℝ) (X P : ℝ → ℝ), 0 < s ∧ q M a s = 0 ∧ X s = 0 ∧ P s = 1 ∧
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun x => X (s+x) / x^2) (𝓝[>] 0) (𝓝 c)) ∧
      Tendsto (fun x => adsRho M a (s+x) * P (s+x) / X (s+x) / adsV M a (s+x)^3)
        (𝓝[>] 0) (𝓝 4) ∧
      ∀ R, s < R → Branch (adsV M a) (adsRho M a) k R X P := by
  obtain ⟨s, hs, he⟩ := horizon_exists hM ha
  obtain ⟨X, P, h⟩ := coefficients hM ha hs hk
  refine ⟨s, fun t => X (t-s), fun t => P (t-s), hs, ?_, ?_, ?_, ?_, ?_,
    fun _ hR => branch hM ha hs he h hR⟩
  · rw [factorization hs he le_rfl, sub_self, zero_mul]
  · simpa only [sub_self] using h.x0
  · simpa only [sub_self] using h.p0
  · refine ⟨first M a s 0 / 2,
      div_pos (div_pos (factor_pos ha hs 0) (pow_pos (lapse_pos hM ha hs 0) 2))
        (by norm_num), ?_⟩
    simpa only [add_sub_cancel_left] using h.lead
  simpa only [add_sub_cancel_left] using leading hM ha hs he h

/-- The singular equation has at most one continuous solution with the
given horizon flux. The comparison solution need not be positive, and
its leading order need not be known. -/
theorem unique (h : Regular A B X P) {Y W : ℝ → ℝ}
    (cy : ContinuousOn Y (Ici 0)) (cw : ContinuousOn W (Ici 0))
    (y0 : Y 0 = 0) (w0 : W 0 = 1)
    (dy : ∀ t, 0 < t → HasDerivAt Y (t * (A t * W t)) t)
    (dw : ∀ t, 0 < t → HasDerivAt W (B t * (Y t / t^2)) t) :
    EqOn X Y (Ici 0) ∧ EqOn P W (Ici 0) := by
  have constant (f : ℝ → ℝ) (cf : ContinuousOn f (Ici 0))
      (df : ∀ t, 0 < t → HasDerivAt f 0 t) (t : ℝ) (ht : 0 ≤ t) : f t = f 0 := by
    rcases ht.eq_or_lt with rfl | hp
    · rfl
    obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hp
      (cf.mono Icc_subset_Ici_self) (fun u hu => df u hu.1)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hp.ne'))
  have de : ∀ t, 0 ≤ t → X t * W t = Y t * P t := by
    have d : ∀ t, 0 < t → HasDerivAt (fun z => X z * W z - Y z * P z) 0 t := by
      intro t ht
      refine (((h.dx t ht).fun_mul (dw t ht)).fun_sub
        ((dy t ht).fun_mul (h.dp t ht))).congr_deriv ?_
      ring
    intro t ht
    have he := constant _ ((h.cx.fun_mul cw).fun_sub (cy.fun_mul h.cp)) d t ht
    rw [h.x0, y0, zero_mul, zero_mul, sub_zero] at he
    exact sub_eq_zero.mp he
  have ep : EqOn P W (Ici 0) := by
    have d : ∀ t, 0 < t → HasDerivAt (fun z => W z / P z) 0 t := by
      intro t ht
      refine ((dw t ht).fun_div (h.dp t ht) (h.pp t ht.le).ne').congr_deriv ?_
      rw [div_eq_zero_iff]
      left
      linear_combination -(B t / t^2) * de t ht.le
    intro t ht
    have hp := h.pp t ht
    have he := constant _ (cw.div h.cp (fun z hz => (h.pp z hz).ne')) d t ht
    change W t / P t = W 0 / P 0 at he
    rw [w0, h.p0, one_div, inv_one, div_eq_iff hp.ne', one_mul] at he
    exact he.symm
  refine ⟨?_, ep⟩
  intro t ht
  have he := de t ht
  rw [← ep ht] at he
  exact mul_right_cancel₀ (h.pp t ht).ne' he

end StellarReconstruction.HorizonBranch
