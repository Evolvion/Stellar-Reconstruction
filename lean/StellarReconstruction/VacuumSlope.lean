import StellarReconstruction.Comparison
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Section VI A. Outward-depth evolution of the vacuum slope and the two
mass-variation quantities in Lemma 2. The open left endpoint is the horizon. -/

noncomputable section
namespace StellarReconstruction.VacuumSlope

open Set Filter Topology Comparison

/-- The trial vacuum has compactness m = μ/r and d = −Λr²/3. -/
def coefficient (h v d : ℝ) : ℝ := 3 * (h + v) - 6 * d / v

theorem lower_coefficient {h v d m : ℝ} (hh : 0 < h) (hm : 0 < m) (hd : 0 ≤ d)
    (hr : h ^ 2 = 1 + d - 2 * m) (hv : h * v = m + d) :
    -3 ≤ coefficient h v d := by
  have hp := pos_of_mul_pos_right (hv.symm ▸ add_pos_of_pos_of_nonneg hm hd) hh.le
  have h₁ : 6 * d / v ≤ 6 * h := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h₂ : h - v ≤ 1 := by
    rcases le_total h 1 with hl | hl
    · linarith
    · rw [← mul_le_mul_iff_right₀ hh]
      nlinarith
  unfold coefficient
  linarith

variable {a b ℓ : ℝ} {K y : ℝ → ℝ}

/-- The factorization at the barrier ℓ−1 avoids a global monotonicity
assumption on the Riccati vector field. -/
theorem barrier {k t : ℝ} (hℓ : 2 ≤ ℓ) (hk : -3 ≤ k) (ht : 0 < t)
    (hbelow : t < ℓ - 1) : 0 ≤ (ℓ - 1) * (ℓ + 2) + k * t - t ^ 2 := by
  have hpos : 0 ≤ ℓ := le_trans (by norm_num : (0 : ℝ) ≤ 2) hℓ
  have h₁ := mul_nonneg (sub_nonneg.mpr hbelow.le)
    (add_nonneg (add_nonneg hpos (by norm_num : (0 : ℝ) ≤ 2)) ht.le)
  have h₂ := mul_nonneg (show 0 ≤ k + 3 by linarith) ht.le
  linarith

/-- The scalar comparison holds on every finite interval beyond the
singular horizon. Positivity is inherited from the regular vacuum branch. -/
theorem from_horizon (hab : a < b) (hℓ : 2 ≤ ℓ)
    (hc : ContinuousOn y (Ioc a b)) (hy : Tendsto y (𝓝[>] a) atTop)
    (hp : ∀ t ∈ Ioo a b, 0 < y t) (hk : ∀ t ∈ Ioo a b, -3 ≤ K t)
    (dy : ∀ t ∈ Ioo a b, HasDerivAt y
      ((ℓ - 1) * (ℓ + 2) + K t * y t - y t ^ 2) t) :
    ℓ - 1 ≤ y b := by
  have hnear : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)
  obtain ⟨x, hx, hstart⟩ := (hnear.and (hy.eventually (eventually_ge_atTop (ℓ - 1)))).exists
  have sub : Icc x b ⊆ Ioc a b := fun _ h => ⟨hx.1.trans_le h.1, h.2⟩
  have sub' : Ioo x b ⊆ Ioo a b := fun _ h => ⟨hx.1.trans h.1, h.2⟩
  apply sub_nonneg.mp
  apply nonneg_from_upper_bound (k := 0) (z := fun t => y t - (ℓ - 1))
    (f := fun t => (ℓ - 1) * (ℓ + 2) + K t * y t - y t ^ 2)
    hx.2.le ((hc.mono sub).sub continuousOn_const) (sub_nonneg.mpr hstart)
  · exact fun t ht => (dy t (sub' ht)).sub_const _
  · intro t ht hn
    rw [zero_mul]
    exact barrier hℓ (hk t (sub' ht)) (hp t (sub' ht)) (sub_neg.mp hn)

/-- The two logarithmic slope combinations. -/
def q (lam y : ℝ) : ℝ := y - lam / y
def j (lam y : ℝ) : ℝ := y + lam / y

variable {lam : ℝ}

/-- The differential of q in any direction is j times that of log y. -/
theorem dq {x r : ℝ} (hy : 0 < y x) (hdy : HasDerivAt y r x) :
    HasDerivAt (fun t => q lam (y t)) (j lam (y x) * (r / y x)) x := by
  refine (hdy.fun_sub ((hasDerivAt_const x lam).fun_div hdy hy.ne')).congr_deriv ?_
  unfold j
  field_simp
  ring

/-- The mass derivative of q follows by differentiating y = U/v²,
where M log U = Q−1 and M v = h+v. -/
theorem mass_dq {U v : ℝ → ℝ} {x h Q : ℝ}
    (hu : 0 < U x) (hv : 0 < v x)
    (du : HasDerivAt U (U x * (Q - 1)) x) (dv : HasDerivAt v (h + v x) x) :
    HasDerivAt (fun t => q lam (U t / v t ^ 2))
      (j lam (U x / v x ^ 2) * (Q - 1 - 2 * (h + v x) / v x)) x := by
  have dy := du.fun_div (dv.fun_mul dv) (mul_ne_zero hv.ne' hv.ne')
  simp only [← sq] at dy
  refine (dq (lam := lam) (y := fun t => U t / v t ^ 2) (x := x) (by positivity : 0 < U x / v x ^ 2) dy).congr_deriv ?_
  field_simp
  ring

/-- The mixed derivatives in [D,M] cancel. Variables r and m on the
subscripts denote the two ordinary partial derivatives, f = log U. -/
theorem commutator {r h v fr fm fh fmix hr hm : ℝ}
    (hrate : r * h * hr = h * v) (hmass : r * h ^ 2 * hm = -h)
    (hdef : fh = r * h ^ 2 * fm) :
    r * h * ((h ^ 2 + 2 * r * h * hr) * fm + r * h ^ 2 * fmix) -
        r * h ^ 2 * (r * hm * fr + r * h * fmix) =
      (h + 2 * v) * fh + r * h * fr := by
  rw [hdef]
  linear_combination 2 * r * h * fm * hrate - r * fr * hmass

/-- The commutator applied to log U gives the radial rate of Q−1.
Here M A = v, M q is given by mass_dq, and D log U = A−q. -/
def commutedRate (lam h v y Q : ℝ) : ℝ :=
  (v - j lam y * (Q - 1 - 2 * (h + v) / v)) +
    (h + 2 * v) * (Q - 1) + (h + v - q lam y)

/-- Equation (32). -/
theorem first_rate (lam h v y Q : ℝ) :
    commutedRate lam h v y Q =
      (h + v - j lam y) * (Q - 1) + v + Z lam h v y Q + 2 * (h + v) * j lam y / v := by
  unfold commutedRate q Z
  ring

/-- Equation (33), from Dv = 3d − Av, Dh = hv and Dq = j(K−q). -/
theorem second_rate (lam h v d y Q : ℝ) (hv : 0 < v) :
    (3 * d - (h + v) * v) * Q + v * commutedRate lam h v y Q -
        j lam y * (coefficient h v d - q lam y) + h * v =
      (v - j lam y) * Z lam h v y Q + 3 * d * (Q + 2 * j lam y / v) := by
  rw [first_rate]
  unfold coefficient q Z
  field_simp
  ring

variable {h v d Q : ℝ → ℝ}

/-- Differentiate the definition of Z with respect to outward depth, starting
from the scalar slope equation and the commuted derivative of Q. -/
theorem radial_Z {x : ℝ} (hv : 0 < v x) (hy : 0 < y x)
    (dh : HasDerivAt h (h x * v x) x)
    (dv : HasDerivAt v (3 * d x - (h x + v x) * v x) x)
    (dy : HasDerivAt y (lam + coefficient (h x) (v x) (d x) * y x - y x ^ 2) x)
    (dQ : HasDerivAt Q (commutedRate lam (h x) (v x) (y x) (Q x)) x) :
    HasDerivAt (fun t => Z lam (h t) (v t) (y t) (Q t))
      ((v x - j lam (y x)) * Z lam (h x) (v x) (y x) (Q x) +
        3 * d x * (Q x + 2 * j lam (y x) / v x)) x := by
  have hdq : HasDerivAt (fun t => q lam (y t))
      (j lam (y x) * (coefficient (h x) (v x) (d x) - q lam (y x))) x := by
    refine (dq (lam := lam) hy dy).congr_deriv ?_
    unfold q
    field_simp
    ring
  exact (((dv.fun_mul dQ).fun_sub hdq).fun_add dh).congr_deriv (second_rate _ _ _ _ _ _ hv)

/-- The horizon ratio y/v → 4 bounds v−j from above near the horizon.
Continuity on the remainder of the interval supplies a global upper bound. -/
theorem upper_from_horizon (hl : 0 < lam)
    (cv : ContinuousOn v (Ioc a b)) (cy : ContinuousOn y (Ioc a b))
    (hv : ∀ t ∈ Ioc a b, 0 < v t) (hy : ∀ t ∈ Ioc a b, 0 < y t)
    (hratio : Tendsto (fun t => y t / v t) (𝓝[>] a) (𝓝 4)) :
    ∃ B, ∀ t ∈ Ioo a b, v t - j lam (y t) ≤ B := by
  have he := hratio.eventually_const_lt (by norm_num : (1 : ℝ) < 4)
  obtain ⟨c, hc, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have cj : ContinuousOn (fun t => j lam (y t)) (Ioc a b) :=
    cy.add (continuousOn_const.div cy (fun t ht => (hy t ht).ne'))
  have sub : Icc c b ⊆ Ioc a b := fun _ h => ⟨hc.trans_le h.1, h.2⟩
  have cf : ContinuousOn (fun t => v t - j lam (y t)) (Icc c b) :=
    (cv.sub cj).mono sub
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn cf).bddAbove
  refine ⟨max 0 B, fun t ht => ?_⟩
  rcases lt_or_ge t c with htc | hct
  · have hm : t ∈ Ioc a b := ⟨ht.1, ht.2.le⟩
    have hh : 1 < y t / v t := hsmall ⟨ht.1, htc⟩
    rw [lt_div_iff₀ (hv t hm), one_mul] at hh
    apply le_max_of_le_left
    unfold j
    linarith [div_pos hl (hy t hm)]
  · exact le_max_of_le_right (hB ⟨t, ⟨hct, ht.2.le⟩, rfl⟩)

/-- Lemma 2 from the vacuum equations in outward depth. S is the continuous
extension of Z, so the horizon values need no pointwise interpretation for
the divergent variables v and y. The Frobenius limits and the commutator
input for Q are hypotheses. No upper bound on the mass is used. -/
theorem vacuum_lemma {m S : ℝ → ℝ} (hab : a < b) (hℓ : 2 ≤ ℓ)
    (hlam : lam = (ℓ - 1) * (ℓ + 2))
    (ch : ContinuousOn h (Ioc a b)) (cv : ContinuousOn v (Ioc a b))
    (cy : ContinuousOn y (Ioc a b)) (cQ : ContinuousOn Q (Icc a b))
    (cS : ContinuousOn S (Icc a b))
    (pos : ∀ t ∈ Ioc a b, 0 < h t ∧ 0 < v t ∧ 0 < y t ∧ 0 < m t ∧ 0 ≤ d t)
    (metric : ∀ t ∈ Ioo a b, h t ^ 2 = 1 + d t - 2 * m t)
    (lapse : ∀ t ∈ Ioo a b, h t * v t = m t + d t)
    (Sdef : ∀ t ∈ Ioc a b, S t = Z lam (h t) (v t) (y t) (Q t))
    (Q0 : Q a = 4) (S0 : S a = 0) (v0 : Tendsto v (𝓝[>] a) atTop)
    (ratio : Tendsto (fun t => y t / v t) (𝓝[>] a) (𝓝 4))
    (dh : ∀ t ∈ Ioo a b, HasDerivAt h (h t * v t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt v (3 * d t - (h t + v t) * v t) t)
    (dy : ∀ t ∈ Ioo a b,
      HasDerivAt y (lam + coefficient (h t) (v t) (d t) * y t - y t ^ 2) t)
    (dQ : ∀ t ∈ Ioo a b, HasDerivAt Q (commutedRate lam (h t) (v t) (y t) (Q t)) t) :
    1 < Q b ∧ 0 ≤ Z lam (h b) (v b) (y b) (Q b) ∧ ℓ - 1 ≤ y b := by
  have hl : 0 < lam := by rw [hlam]; exact mul_pos (by linarith) (by linarith)
  have hv : ∀ t ∈ Ioc a b, 0 < v t := fun t ht => (pos t ht).2.1
  have hy : ∀ t ∈ Ioc a b, 0 < y t := fun t ht => (pos t ht).2.2.1
  have sub : Ioo a b ⊆ Ioc a b := fun _ h => ⟨h.1, h.2.le⟩
  have y0 : Tendsto y (𝓝[>] a) atTop := by
    refine tendsto_atTop_mono' _ ?_ v0
    filter_upwards [ratio.eventually_const_lt (by norm_num : (1 : ℝ) < 4),
      Ioo_mem_nhdsGT hab] with t ht ht'
    exact (one_lt_div (hv t (sub ht'))).mp ht |>.le
  have coeff : ∀ t ∈ Ioo a b, -3 ≤ coefficient (h t) (v t) (d t) := by
    intro t ht
    obtain ⟨hh, _, _, hm, hd⟩ := pos t (sub ht)
    exact lower_coefficient hh hm hd (metric t ht) (lapse t ht)
  have hb := from_horizon hab hℓ cy y0 (fun t ht => hy t (sub ht)) coeff
    (by rw [← hlam]; exact dy)
  have cj : ContinuousOn (fun t => j lam (y t)) (Ioc a b) :=
    cy.add (continuousOn_const.div cy (fun t ht => (hy t ht).ne'))
  obtain ⟨B,hB⟩ := upper_from_horizon hl cv cy hv hy ratio
  rw [← Sdef b ⟨hab, le_rfl⟩, and_assoc.symm]
  refine ⟨vacuum_signs (v := v) (d := d) (j := fun t => j lam (y t))
    (A := fun t => h t + v t) (upper := B) hab cQ cS (by linarith) S0.ge
    ((ch.add cv).sub cj) hB ?_ ?_ ?_, hb⟩
  · intro t ht
    obtain ⟨hh, hv', hy', _, hd⟩ := pos t (sub ht)
    exact ⟨hv', add_pos hy' (div_pos hl hy'), add_pos hh hv', hd⟩
  · intro t ht
    rw [Sdef t (sub ht), ← first_rate]
    exact dQ t ht
  · intro t ht
    have e : S =ᶠ[𝓝 t] fun u => Z lam (h u) (v u) (y u) (Q u) :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun u hu => Sdef u (sub hu))
    rw [Sdef t (sub ht)]
    exact (radial_Z (hv t (sub ht)) (hy t (sub ht)) (dh t ht) (dv t ht)
      (dy t ht) (dQ t ht)).congr_of_eventuallyEq e

end StellarReconstruction.VacuumSlope
