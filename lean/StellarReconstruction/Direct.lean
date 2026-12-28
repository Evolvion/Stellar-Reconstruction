import StellarReconstruction.Energy
import StellarReconstruction.Interpolate

/-! Discrete uniqueness using finite interpolation. The only analytic functions
used here interpolate finitely many nodes and a single test point at a time. -/

noncomputable section
namespace StellarReconstruction.Direct

open Metric Set Blaschke Inverse Spectral Sampling

def Interpolates (w : ℝ → ℝ) : Prop :=
  ∀ s : Finset ℝ, (∀ t ∈ s, 0 < t) → ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1) ∧
    ∀ t ∈ s, F ↑(Pick.node t) = ↑(w t)

variable {ι : Type*} {w v f g ψ φ : ℝ → ℝ}

theorem finite_test (hw : Interpolates w) (hv : Interpolates v)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hs : ∀ i, w (frequency (l i)) = v (frequency (l i)))
    {t : ℝ} (ht : 0 < t) (u : Finset ι) :
    |w t - v t| * (1 + weight ↑(Pick.node t) * ∑ i ∈ u, (1 - node (l i))) ≤ 2 := by
  classical
  let s := insert t (u.image (fun i => frequency (l i)))
  have hp : ∀ y ∈ s, 0 < y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact lt_of_lt_of_le zero_lt_one (frequency_bounds (hl i)).1
  obtain ⟨F, hF, bF, pF⟩ := hw s hp
  obtain ⟨G, hG, bG, pG⟩ := hv s hp
  have hb : ∀ z ∈ ball (0 : ℂ) 1, ‖(F - G) z‖ ≤ 2 := by
    intro z hz
    exact (norm_sub_le _ _).trans (by linarith [bF z hz, bG z hz])
  have zeros : ∀ i ∈ u, (F - G) ↑(node (l i)) = 0 := by
    intro i hi
    have mem : frequency (l i) ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
    change F ↑(Pick.node (frequency (l i))) - G ↑(Pick.node (frequency (l i))) = 0
    rw [pF _ mem, pG _ mem, hs, sub_self]
  have inj : Function.Injective (fun i => node (l i)) := by
    intro i j he
    apply hinj
    rcases lt_trichotomy (l i) (l j) with h | h | h
    · exact ((node_strict (hl i) h).ne he).elim
    · exact h
    · exact ((node_strict (hl j) h).ne he.symm).elim
  have hm : (Pick.node t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact Pick.node_abs ht
  have h := finite_estimate (fun i => (node_bounds (hl i)).1)
    (fun i => (node_bounds (hl i)).2.1) inj u (hF.sub hG) hb zeros hm
  have mem : t ∈ s := Finset.mem_insert_self _ _
  rw [Pi.sub_apply, pF _ mem, pG _ mem, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

/-- The interpolants may be different for every finite set. The test value
is fixed, hence a nonzero discrepancy would uniformly bound all partial sums. -/
theorem determine_values (hw : Interpolates w) (hv : Interpolates v)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |node (l i)|))
    (hs : ∀ i, w (frequency (l i)) = v (frequency (l i))) :
    EqOn w v (Ioi 0) := by
  intro t ht
  by_contra he
  have ha := abs_pos.mpr (sub_ne_zero.mpr he)
  have hm : (Pick.node t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact Pick.node_abs ht
  apply hd
  refine summable_of_sum_le (c := 2 / (|w t - v t| * weight ↑(Pick.node t))) ?_ ?_
  · intro i
    change 0 ≤ 1 - |node (l i)|
    rw [abs_of_nonneg (node_bounds (hl i)).1]
    exact sub_nonneg.mpr (node_bounds (hl i)).2.1.le
  intro u
  simp_rw [abs_of_nonneg (node_bounds (hl _)).1]
  apply (le_div_iff₀ (mul_pos ha (weight_pos hm))).mpr
  have h := finite_test hw hv l hl hinj hs ht u
  nlinarith only [h, ha]

theorem response_pos (hf : Regular f) (hr : Response f ψ) {k : ℝ} (hk : 0 < k) : 0 < ψ k := by
  obtain ⟨Y, P, hy, he⟩ := hr k hk
  rw [← he]
  exact div_pos (neg_pos.mpr (WeylSolution.derivative_neg hf.pos hk hy le_rfl)) (hy.pos 0 le_rfl)

/-- Recover the response from the real Cayley values at every frequency. -/
theorem response_unique (hf : Regular f) (hg : Regular g)
    (hr : Response f ψ) (hs : Response g φ)
    (hw : Interpolates (Pick.value ψ)) (hv : Interpolates (Pick.value φ))
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |node (l i)|))
    (he : ∀ i, ψ (eigenvalue (l i)) = φ (eigenvalue (l i))) : EqOn ψ φ (Ioi 0) := by
  have eq : ∀ i, Pick.value ψ (frequency (l i)) = Pick.value φ (frequency (l i)) := by
    intro i
    rw [Pick.value, Pick.value, frequency_squared (hl i), he i]
  intro k hk
  have ht := Real.sqrt_pos.mpr (mem_Ioi.mp hk)
  have h := determine_values hw hv l hl hinj hd eq (mem_Ioi.mpr ht)
  rw [Pick.value, Pick.value, Real.sq_sqrt (mem_Ioi.mp hk).le,
    div_eq_div_iff (add_pos (response_pos hf hr hk) ht).ne'
      (add_pos (response_pos hg hs hk) ht).ne'] at h
  apply mul_left_cancel₀ ht.ne'
  nlinarith only [h]

theorem interpolates_response (hf : Regular f) (hr : Response f ψ) :
    Interpolates (Pick.value ψ) :=
  fun s hs => Interpolate.interpolate hs (Energy.positive hf hr s hs)

/-- Discrete determination of responses directly from the real string ODE.
The hypothesis is the existence of positive decaying solutions at each
positive parameter. No integral representation is used. -/
theorem determine_response (hf : Regular f) (hg : Regular g)
    (hr : Response f ψ) (hs : Response g φ)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 - |node (l i)|))
    (he : ∀ i, ∃ u, Slope f (eigenvalue (l i)) u ∧ Slope g (eigenvalue (l i)) u) :
    EqOn ψ φ (Ioi 0) := by
  refine response_unique hf hg hr hs (interpolates_response hf hr)
    (interpolates_response hg hs) l hl hinj hd ?_
  intro i
  obtain ⟨u, h₁, h₂⟩ := he i
  have hk := eigenvalue_pos (hl i)
  exact (slope_eq hf hr hk h₁).trans (slope_eq hg hs hk h₂).symm

end StellarReconstruction.Direct
