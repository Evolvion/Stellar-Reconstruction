import StellarReconstruction.Duhamel
import StellarReconstruction.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Reconstruction in the common inward depth coordinate. The reduced
background equations are regular through equilibrium density jumps. -/

noncomputable section
namespace StellarReconstruction.Reconstruction
open Set Filter Topology

/-- t = 0 is an exterior sphere, with a vacuum extension to smaller depths. -/
structure Profile where
  r : ℝ → ℝ
  N : ℝ → ℝ
  h : ℝ → ℝ
  v : ℝ → ℝ
  m : ℝ → ℝ
  p : ℝ → ℝ

def A (x : Profile) (t : ℝ) : ℝ := x.h t + x.v t
def B (x : Profile) (t : ℝ) : ℝ := 1 / (x.r t * x.N t)
def D (x : Profile) (t : ℝ) : ℝ := A x t * B x t

/-- Reduced background equations, with a = -Λ/3 and b = √f in depth. -/
structure Background (a : ℝ) (b : ℝ → ℝ) (x : Profile) : Prop where
  radius : ∀ t, 0 ≤ t → 0 < x.r t
  lapse : ∀ t, 0 ≤ t → 0 < x.N t
  metric : ∀ t, 0 ≤ t → 0 < x.h t
  slope : ∀ t, 0 ≤ t → 0 ≤ x.v t
  cont : ContinuousOn x.h (Ici 0)
  dr : ∀ t, 0 ≤ t → HasDerivAt x.r (-(x.r t) * x.h t) t
  dN : ∀ t, 0 ≤ t → HasDerivAt x.N (-(x.v t) * x.N t) t
  dA : ∀ t, 0 ≤ t → HasDerivAt (A x) (1 - A x t ^ 2 + 2 * x.v t ^ 2) t
  input : ∀ t, 0 ≤ t → b t = x.v t ^ 2 / (x.r t * x.N t)
  radial : ∀ t, 0 ≤ t → x.h t ^ 2 = 1 - 2 * (x.m t / x.r t) + a * x.r t ^ 2
  hydro : ∀ t, 0 ≤ t → x.h t * x.v t =
    x.m t / x.r t + 4 * Real.pi * x.r t ^ 2 * x.p t + a * x.r t ^ 2

structure SameSphere (x y : Profile) : Prop where
  radius : x.r 0 = y.r 0
  lapse : x.N 0 = y.N 0
  metric : x.h 0 = y.h 0
  slope : x.v 0 = y.v 0

structure SameProfile (x y : Profile) : Prop where
  radius : EqOn x.r y.r (Ici 0)
  lapse : EqOn x.N y.N (Ici 0)
  metric : EqOn x.h y.h (Ici 0)
  slope : EqOn x.v y.v (Ici 0)
  mass : EqOn x.m y.m (Ici 0)
  pressure : EqOn x.p y.p (Ici 0)

variable {a : ℝ} {b : ℝ → ℝ} {x y : Profile}

theorem linear_system (hx : Background a b x) : Duhamel.Solves (B x) (D x) b := by
  have aux := fun t ht => Geometry.linearize (A := A x) (v := x.v t)
    (Geometry.inward_radius (v := x.v t) (hx.dr t ht) (hx.dN t ht)) (hx.dA t ht)
    (mul_pos (hx.radius t ht) (hx.lapse t ht)) (hx.input t ht)
  exact ⟨fun t ht => (aux t ht).1, fun t ht => (aux t ht).2⟩

/-- The areal radius by quadrature between equations (27) and (28). -/
theorem radius_formula (hx : Background a b x) {t : ℝ} (ht : 0 ≤ t) :
    x.r t = x.r 0 * Real.exp (-(∫ u in (0 : ℝ)..t, x.h u)) := by
  have incl : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hd : ∀ u ∈ uIcc 0 t, HasDerivAt (fun z => Real.log (x.r z)) (-x.h u) u := by
    intro u hu
    have hu' : 0 ≤ u := incl hu
    have hr := (hx.radius u hu').ne'
    refine ((hx.dr u hu').log hr).congr_deriv ?_
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun u => -x.h u) hd (hx.cont.neg.mono incl).intervalIntegrable
  rw [intervalIntegral.integral_neg] at hi
  rw [hi, Real.exp_sub, Real.exp_log (hx.radius t ht), Real.exp_log (hx.radius 0 le_rfl)]
  have hn := (hx.radius 0 le_rfl).ne'
  field_simp

theorem read_rates (hx : Background a b x) {t : ℝ} (ht : 0 ≤ t) :
    A x t = D x t / B x t ∧ x.v t = Real.sqrt (b t / B x t) ∧
    x.h t = D x t / B x t - Real.sqrt (b t / B x t) := by
  apply Geometry.recover_rates _ (hx.slope t ht) rfl _ rfl
  · exact one_div_pos.mpr (mul_pos (hx.radius t ht) (hx.lapse t ht))
  · rw [hx.input t ht, B, mul_one_div]

theorem read_fields (hx : Background a b x) {t : ℝ} (ht : 0 ≤ t) :
    x.N t = 1 / (x.r t * B x t) ∧
    x.m t = x.r t / 2 * (1 + a * x.r t ^ 2 - x.h t ^ 2) ∧
    x.p t = (A x t ^ 2 - x.v t ^ 2 - 1 - 3 * a * x.r t ^ 2) /
      (8 * Real.pi * x.r t ^ 2) := by
  obtain ⟨hn, hm, hp⟩ := Geometry.recover_background
    (hx.radius t ht) (hx.lapse t ht) rfl (hx.radial t ht) (hx.hydro t ht) rfl
  exact ⟨hn, hm, Geometry.recover_pressure (hx.radius t ht) hp⟩

/-- Theorem 1 after the string has been identified. No derivative of b or of
the mass is used to establish equality of pressure, mass and geometry. -/
theorem profile_unique (hx : Background a b x) (hy : Background a b y)
    (hb : ContinuousOn b (Ici 0)) (h0 : SameSphere x y) : SameProfile x y := by
  have initB : B x 0 = B y 0 := by simp only [B, h0.radius, h0.lapse]
  have initD : D x 0 = D y 0 := by simp only [D, A, initB, h0.metric, h0.slope]
  obtain ⟨hB, hD⟩ := Duhamel.unique (linear_system hx) (linear_system hy) hb initB initD
  have rates : ∀ t ∈ Ici (0 : ℝ), A x t = A y t ∧ x.v t = y.v t ∧ x.h t = y.h t := by
    intro t ht
    obtain ⟨fa, fv, fh⟩ := read_rates hx ht
    obtain ⟨ga, gv, gh⟩ := read_rates hy ht
    rw [hB ht, hD ht] at fa fh
    rw [hB ht] at fv
    exact ⟨fa.trans ga.symm, fv.trans gv.symm, fh.trans gh.symm⟩
  have hh : EqOn x.h y.h (Ici 0) := fun t ht => (rates t ht).2.2
  have hr : EqOn x.r y.r (Ici 0) := by
    intro t ht
    have incl : uIcc 0 t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    rw [radius_formula hx ht, radius_formula hy ht, h0.radius,
      intervalIntegral.integral_congr (hh.mono incl)]
  have fields : ∀ t ∈ Ici (0 : ℝ), x.N t = y.N t ∧ x.m t = y.m t ∧ x.p t = y.p t := by
    intro t ht
    obtain ⟨fn', fm, fp⟩ := read_fields hx ht
    obtain ⟨gn, gm, gp⟩ := read_fields hy ht
    rw [hr ht, hB ht] at fn'
    rw [hr ht, hh ht] at fm
    rw [hr ht, (rates t ht).1, (rates t ht).2.1] at fp
    exact ⟨fn'.trans gn.symm, fm.trans gm.symm, fp.trans gp.symm⟩
  exact ⟨hr, fun t ht => (fields t ht).1, hh, fun t ht => (rates t ht).2.1,
    fun t ht => (fields t ht).2.1, fun t ht => (fields t ht).2.2⟩

/-- At positive depth, pressure becomes positive just inside this point. -/
def Surface (x : Profile) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ t, 0 ≤ t → (0 < x.p t ↔ s < t)

theorem surface_unique (h : SameProfile x y) {s t : ℝ}
    (hs : Surface x s) (ht : Surface y t) : s = t ∧ x.r s = y.r t := by
  have hst : s = t := by
    apply le_antisymm
    · by_contra! hlt
      have hp := (ht.2 s hs.1).mpr hlt
      rw [← h.pressure hs.1] at hp
      exact lt_irrefl s ((hs.2 s hs.1).mp hp)
    · by_contra! hlt
      have hp := (hs.2 t ht.1).mpr hlt
      rw [h.pressure ht.1] at hp
      exact lt_irrefl t ((ht.2 t ht.1).mp hp)
  exact ⟨hst, (h.radius hs.1).trans (congrArg y.r hst)⟩

/-- At any common ordinary point, use dm/dt = -4πr³h ε. -/
theorem density_unique (hx : Background a b x) (h : SameProfile x y)
    {t ε₁ ε₂ : ℝ} (ht : 0 < t)
    (dx : HasDerivAt x.m (-(4 * Real.pi * x.r t ^ 3 * x.h t) * ε₁) t)
    (dy : HasDerivAt y.m (-(4 * Real.pi * y.r t ^ 3 * y.h t) * ε₂) t) :
    ε₁ = ε₂ := by
  have ev : y.m =ᶠ[𝓝 t] x.m :=
    eventually_of_mem (Ici_mem_nhds ht) fun _ hu => (h.mass hu).symm
  have he := (dx.congr_of_eventuallyEq ev).unique dy
  rw [← h.radius ht.le, ← h.metric ht.le] at he
  have hp := mul_pos (mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) Real.pi_pos)
    (pow_pos (hx.radius t ht.le) 3)) (hx.metric t ht.le)
  exact mul_left_cancel₀ (neg_ne_zero.mpr hp.ne') he

end StellarReconstruction.Reconstruction
