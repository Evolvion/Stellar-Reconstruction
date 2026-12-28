import StellarReconstruction.FluidBounds
import StellarReconstruction.LayerState
import StellarReconstruction.Surface

/-! The coefficient estimate (45) and positivity of mass arbitrarily close
to the surface, from the inward background system on its first phase. -/

noncomputable section
namespace StellarReconstruction.FluidLayer

open Set Fluid Layer

/-- B is the available depth in a single smooth phase, bounded away from
the center and the vacuum horizon. Traces at 0 are taken from the fluid. -/
structure Background (u v : ℝ → State) (g : ℝ → ℝ) (B : ℝ) : Prop where
  length : 0 < B
  vacuum : ContinuousOn u (Icc 0 B)
  stellar : ContinuousOn v (Icc 0 B)
  same : u 0 = v 0
  vacRate : ∀ z ∈ Ioo 0 B, HasDerivAt u (F (u z)) z
  starRate : ∀ z ∈ Ioo 0 B, HasDerivAt v (F (v z) + g z • G (v z)) z
  slopes : ∀ z ∈ Icc 0 B, 0 < (u z).2.1 ∧ 0 < (v z).2.1
  pressure : ∀ z ∈ Ioc 0 B, (u z).2.2.2 = 0 ∧ 0 < (v z).2.2.2
  cont : ContinuousOn g (Icc 0 B)
  nonneg : ∀ z ∈ Icc 0 B, 0 ≤ g z

def vacuumK (u : ℝ → State) (z : ℝ) : ℝ := K₀ (u z)
def stellarK (v : ℝ → State) (g : ℝ → ℝ) (z : ℝ) : ℝ := K₀ (v z) - 2 * g z

/-- Substitute E = v g in the four depth equations (including the derivative
of the factor 4πr² in P). -/
theorem state_equations {h v D P : ℝ → ℝ} {z E g : ℝ}
    (he : E = v z * g)
    (dh : HasDerivAt h (-h z * v z + E + P z) z)
    (dv : HasDerivAt v ((h z + v z) * v z - E - 3 * P z - 3 * D z) z)
    (dd : HasDerivAt D (-2 * h z * D z) z)
    (dp : HasDerivAt P (v z * (E + P z) - 2 * h z * P z) z) :
    let x := fun t => (h t, v t, D t, P t)
    HasDerivAt x (F (x z) + g • G (x z)) z := by
  dsimp only
  refine (dh.prodMk (dv.prodMk (dd.prodMk dp))).congr_deriv ?_
  rw [he]
  ext <;> simp [F, G] <;> ring

variable {u v : ℝ → State} {g : ℝ → ℝ} {B : ℝ}

/-- If there were no matter on an initial segment, the two states would
agree at its interior endpoint, contradicting the fluid pressure. -/
theorem mass_positive (h : Background u v g B) {b L : ℝ} (hb : b ≤ B) (hl : 0 < L)
    (bound : ∀ z ∈ Icc 0 b, ‖u z - v z‖ ≤ 2 * L * cumulative g z) :
    ∀ z ∈ Ioc 0 b, 0 < cumulative g z := by
  intro z hz
  obtain ⟨hu, hv⟩ := h.pressure z ⟨hz.1, hz.2.trans hb⟩
  have ne : u z ≠ v z := by
    intro he
    rw [he] at hu
    exact hv.ne' hu
  exact pos_of_mul_pos_right
    ((norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le (bound z ⟨hz.1.le, hz.2⟩))
    (by positivity)

/-- A common physical boundary state yields (45) and the other coefficient
bounds on a sufficiently thin layer. No comparison of the two slopes is used. -/
theorem coefficients (h : Background u v g B) :
    ∃ b C, LayerData g (vacuumK u) (stellarK v g) b B C := by
  obtain ⟨L, hl, hL⟩ := FluidBounds.bounds h.length h.vacuum h.stellar h.slopes
  let b := min (B / 2) (1 / (2 * L))
  have hB := h.length
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hlt : b < B := (min_le_left _ _).trans_lt (by linarith)
  have hs : 2 * L * b ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have sub : Icc 0 b ⊆ Icc 0 B := Icc_subset_Icc_right hlt.le
  have bd := LayerState.estimate hb hl hs (h.cont.mono sub)
    (fun z hz => h.nonneg z (sub hz)) (h.vacuum.mono sub) (h.stellar.mono sub)
    h.same (fun z hz => h.vacRate z ⟨hz.1, hz.2.trans hlt⟩)
    (fun z hz => h.starRate z ⟨hz.1, hz.2.trans hlt⟩) continuous_F continuous_G
    (fun z hz => (hL z (sub hz)).1) (fun z hz => (hL z (sub hz)).2.1)
  have mass := mass_positive h hlt.le hl bd
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hB.le) h.cont
  have hg := h.nonneg x hx
  let C := L + 2 * g x + 2 * L ^ 2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨b, C, ⟨⟨hb, h.cont.mono sub, fun z hz => h.nonneg z (sub hz), mass⟩,
    hlt, hc, ?_, ?_, ?_⟩⟩
  · intro z hz
    obtain ⟨_, _, _, h1, h2⟩ := hL z hz
    have hu : g z ≤ g x := hmax hz
    unfold vacuumK stellarK C
    constructor
    · nlinarith
    · rw [abs_le]
      constructor <;> nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2, h.nonneg z hz]
  · intro z hz
    exact (show g z ≤ g x from hmax (sub hz)).trans (by unfold C; nlinarith)
  · intro z hz
    have hJ : 0 ≤ cumulative g z := intervalIntegral.integral_nonneg hz.1
      (fun t ht => h.nonneg t ⟨ht.1, ht.2.trans (sub hz).2⟩)
    rw [vacuumK, stellarK, show K₀ (u z) - (K₀ (v z) - 2 * g z) - 2 * g z =
      K₀ (u z) - K₀ (v z) by ring]
    apply (hL z (sub hz)).2.2.1.trans
    have hc' : 2 * L ^ 2 ≤ C := by unfold C; linarith
    nlinarith only [mul_le_mul_of_nonneg_left (bd z hz) hl.le,
      mul_le_mul_of_nonneg_right hc' hJ]

open Filter Topology Sampling RadiusLaws

theorem surface_estimate (h : Background u v g B) {Y W : ℕ → ℝ → ℝ}
    (hp : ∀ᶠ l in atTop, Pair (vacuumK u) (stellarK v g) (Y l) (W l) (frequency l) B) :
    SurfaceEstimate (fun l => Y l 0 - W l 0) := by
  obtain ⟨_, _, hd⟩ := coefficients h
  exact Surface.estimate hd hp

end StellarReconstruction.FluidLayer
