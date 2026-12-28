import StellarReconstruction.PhysicalRecovery

/-! A forward problem for one string. Transfer columns for Y'' = z² f Y
are evaluated at fixed finite positions. -/

noncomputable section
namespace StellarReconstruction.InverseContinuum

open Set Filter Topology Inverse WeylSolution Depth

/-- At fixed x, A is the cosine column and B the sine column multiplied
by z. Their normalizations are taken at zero frequency. The last estimate
concerns evaluation of one decaying solution. -/
structure Columns (f : ℝ → ℝ) (x : ℝ) where
  A : ℂ → ℂ
  B : ℂ → ℂ
  entireA : Differentiable ℂ A
  entireB : Differentiable ℂ B
  zeroA : A 0 = 1
  zeroB : B 0 = 0
  derivB : HasDerivAt B (x : ℂ) 0
  evenA : ∀ z, A (-z) = A z
  oddB : ∀ z, B (-z) = -B z
  K : ℝ
  pos : 0 < K
  boundA : ∀ z : ℂ, ‖A z‖ ≤ K * Real.exp (|z.re| * depth f x)
  boundB : ∀ z : ℂ, ‖B z‖ ≤ K * Real.exp (|z.re| * depth f x)
  boundY : ∀ k : ℝ, 0 < k → ∀ Y P, Decaying f (k ^ 2) Y P →
    ‖A k - ((-P 0 / Y 0 / k : ℝ) : ℂ) * B k‖ ≤ K * Real.exp (-k * depth f x)

/-- A family of local, single-string forward estimates. -/
def Forward (f : ℝ → ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → Nonempty (Columns f x)

def Controlled (f : ℝ → ℝ) (x C : ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ Ioo 0 x, t ∉ S → ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ C * f t

/-- Control of the logarithmic derivative on compact intervals, away
from finitely many phase boundaries. -/
def LocalControl (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∃ (C : ℝ) (S : Set ℝ), 0 ≤ C ∧ S.Finite ∧ Controlled f x C S

theorem piecewise {x : ℝ} {S : Set ℝ} {u : ℝ → ℝ} (hs : S.Finite)
    (hc : ContinuousOn u (Icc 0 x))
    (hd : ∀ t ∈ Ioo 0 x, t ∉ S → ∃ d : ℝ, HasDerivAt u d t ∧ d ≤ 0) :
    AntitoneOn u (Icc 0 x) := by
  intro a ha b hb hab
  suffices ∀ T : Set ℝ, T.Finite → ∀ p q : ℝ, 0 ≤ p → q ≤ x → p ≤ q →
      (∀ t ∈ Ioo p q, t ∉ T → ∃ d : ℝ, HasDerivAt u d t ∧ d ≤ 0) → u q ≤ u p by
    exact this S hs a b ha.1 hb.2 hab (fun t ht => hd t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩)
  intro T hT
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro p q hp hq hpq h
    have hu : AntitoneOn u (Icc p q) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv u) (convex_Icc p q)
        (hc.mono (Icc_subset_Icc hp hq)) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨d, du, _⟩ := h t ht (by simp)
        exact du.differentiableAt.hasDerivAt.hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨d, du, hn⟩ := h t ht (by simp)
        rwa [du.deriv]
    exact hu (left_mem_Icc.mpr hpq) (right_mem_Icc.mpr hpq) hpq
  | @insert c T _ _ ih =>
    intro p q hp hq hpq h
    by_cases hmem : c ∈ Ioo p q
    · have h₁ := ih p c hp (hmem.2.le.trans hq) hmem.1.le fun t ht hn =>
        h t ⟨ht.1, ht.2.trans hmem.2⟩ (by simp [ht.2.ne, hn])
      have h₂ := ih c q (hp.trans hmem.1.le) hq hmem.2.le fun t ht hn =>
        h t ⟨hmem.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', hn])
      exact h₂.trans h₁
    exact ih p q hp hq hpq fun t ht hn =>
      h t ht (by simp [ne_of_mem_of_not_mem ht hmem, hn])

end StellarReconstruction.InverseContinuum
