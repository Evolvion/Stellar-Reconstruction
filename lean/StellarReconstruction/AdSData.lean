import StellarReconstruction.PhysicalRecovery
import StellarReconstruction.ExteriorOrder

/-! Section III B. Use the actual AdS boundary slope without an assumed
transfer matrix. The two exterior modes may have different normalizations. -/

noncomputable section
namespace StellarReconstruction.AdSData

open Set Filter Topology PhysicalRecovery TidalMode ExteriorOrder Spectral
  Inverse TheoremOne IntegralInverse

variable {ι : Type*} {M L r : ℝ} {l : ℕ} {u : ℝ}
  {p q : Star (1 / L ^ 2) M r}

/-- A physical mode up to the reference sphere, an exterior continuation
satisfying (18), and the observed limit u = lim LΠ/X. -/
def Measured (p : Star (1 / L ^ 2) M r) (l : ℕ) (u : ℝ) : Prop :=
  let v := adsV M (1 / L ^ 2)
  let ρ := adsRho M (1 / L ^ 2)
  ∃ (m : Mode) (X P : ℝ → ℝ), Physical p.x p.τ l m ∧
    X r = field m 0 ∧ P r = -inward m 0 ∧
    ContinuousOn X (Ici r) ∧ ContinuousOn P (Ici r) ∧
    (∀ t, r < t → HasDerivAt X (P t / v t ^ 2) t) ∧
    (∀ t, r < t → HasDerivAt P (eigenvalue l * (v t / ρ t) ^ 2 * X t) t) ∧
    Tendsto (fun t => L * P t / X t) atTop (𝓝 u)

theorem continuation (hl : 2 ≤ l) (h : Measured p l u) :
    ∃ X P, Branch (adsV M (1 / L ^ 2)) (adsRho M (1 / L ^ 2)) (eigenvalue l) r X P ∧
      Tendsto (fun t => L * P t / X t) atTop (𝓝 u) ∧
      Slope (string p) (eigenvalue l) (P r / X r) := by
  obtain ⟨m, X, P, hm, hx, hp, cx, cp, dx, dp, ht⟩ := h
  have hd := decaying p.phases p.coordinate p.active hl hm
  have neg := WeylSolution.derivative_neg (reduced p).regular.pos (eigenvalue_pos hl) hd
    (show (0 : ℝ) ≤ 0 from le_rfl)
  refine ⟨X, P, ⟨cx, cp, dx, dp, ?_, ?_⟩, ht, _, _, hd, ?_⟩
  · rw [hx]
    exact hd.pos 0 le_rfl
  · rw [hp]
    exact neg_pos.mpr neg
  rw [hp, hx]

/-- At fixed mass and clock, equality of the asymptotic data forces the
same logarithmic slope on the sphere. The lapse need only be positive. -/
theorem transfer (hM : 0 < M) (hL : 0 < L) (hl : 2 ≤ l)
    (hx : Measured p l u) (hy : Measured q l u) :
    ∃ w, Slope (string p) (eigenvalue l) w ∧ Slope (string q) (eigenvalue l) w := by
  obtain ⟨X, P, bx, lx, sx⟩ := continuation hl hx
  obtain ⟨Y, Q, by', ly, sy⟩ := continuation hl hy
  have hr : 0 < r := p.sphere.radius ▸ p.phases.radius 0 le_rfl
  have hq : 0 < RadiusLaws.q M (1 / L ^ 2) r := by
    have e := p.phases.radial 0 le_rfl
    rw [p.sphere.radius, p.sphere.mass, ← mul_div_assoc] at e
    unfold RadiusLaws.q
    rw [← e]
    exact pow_pos (p.phases.metric 0 le_rfl) 2
  have k := eigenvalue_pos hl
  have hc := ads_rate_cont (lam := eigenvalue l) hM (by positivity) hr hq
  have hi := ads_rate_integrable hM (by positivity) hr hq k
  obtain ⟨x, b, px, _, tx, tb⟩ := branch_limits k bx hc hi
  obtain ⟨y, d, py, _, ty, td⟩ := branch_limits k by' hc hi
  have e := (tendsto_nhds_unique ((tb.const_mul L).div tx px.ne') lx).trans
    (tendsto_nhds_unique ly ((td.const_mul L).div ty py.ne'))
  rw [div_eq_div_iff px.ne' py.ne', mul_assoc, mul_assoc] at e
  have det : Tendsto (fun _ : ℝ => P r * Y r - Q r * X r) atTop (𝓝 (b * y - d * x)) := by
    apply ((tb.mul ty).sub (td.mul tx)).congr'
    filter_upwards [eventually_ge_atTop r] with t ht
    exact StringModel.wronskian_invariant ht
      (bx.contX.mono Icc_subset_Ici_self) (bx.contP.mono Icc_subset_Ici_self)
      (by'.contX.mono Icc_subset_Ici_self) (by'.contP.mono Icc_subset_Ici_self)
      (fun z hz => bx.dX z hz.1) (fun z hz => bx.dP z hz.1)
      (fun z hz => by'.dX z hz.1) (fun z hz => by'.dP z hz.1)
  have he := tendsto_nhds_unique tendsto_const_nhds det
  rw [mul_left_cancel₀ hL.ne' e, sub_self] at he
  refine ⟨_, sx, ?_⟩
  rw [(div_eq_div_iff bx.xR.ne' by'.xR.ne').mpr (sub_eq_zero.mp he)]
  exact sy

theorem reconstruct (he : EqOn (string p) (string q) (Ici 0)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields := by
  obtain ⟨ξ, cx, bx⟩ := background_in_depth (reduced p)
  obtain ⟨η, cy, by'⟩ := background_in_depth (reduced q)
  have hp := Depth.unique_from_string (reduced p).regular.cont (reduced p).regular.pos
    he cx cy bx by' p.sphere q.sphere
  exact recover (reduced p) hp (depth_radius_zero p.phases p.coordinate)
    p.represents q.represents p.pressure q.pressure

theorem single_star (inv : StringInjectivity) (hM : 0 < M) (hL : 0 < L)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hinj : Function.Injective l)
    (hd : ¬ Summable (fun i => 1 / (l i : ℝ))) (d : ι → ℝ)
    (hx : ∀ i, Measured p (l i) (d i)) (hy : ∀ i, Measured q (l i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields := by
  have hf := (reduced p).regular
  have hg := (reduced q).regular
  obtain ⟨ψ, hp, hq⟩ := Uniqueness.common_response hf hg l hl hinj
    (Sampling.disk_divergence l hl hd) (fun i => transfer hM hL (hl i) (hx i) (hy i))
  exact reconstruct (DepthChart.eqOn_of_ae hf.cont hg.cont (inv _ _ ψ hf hg hp hq))

theorem ordered (ho : OrderedPrimitives (string p) (string q))
    (hM : 0 < M) (hL : 0 < L)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hu : ∀ n : ℕ, ∃ i, n ≤ l i)
    (d : ι → ℝ) (hx : ∀ i, Measured p (l i) (d i)) (hy : ∀ i, Measured q (l i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields := by
  apply reconstruct
  refine IntegralInverse.injective (reduced p).regular (reduced q).regular ?_ ho
  intro b hb
  obtain ⟨n, hn⟩ := exists_nat_gt (b + 2)
  obtain ⟨i, hi⟩ := hu n
  obtain ⟨w, hw⟩ := transfer hM hL (hl i) (hx i) (hy i)
  refine ⟨eigenvalue (l i), w, ?_, hw⟩
  have h : b + 2 < (l i : ℝ) := hn.trans_le (by exact_mod_cast hi)
  unfold eigenvalue
  nlinarith

theorem analytic (hf : RightAnalytic (string p)) (hg : RightAnalytic (string q))
    (hM : 0 < M) (hL : 0 < L)
    (l : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hu : ∀ n : ℕ, ∃ i, n ≤ l i)
    (d : ι → ℝ) (hx : ∀ i, Measured p (l i) (d i)) (hy : ∀ i, Measured q (l i) (d i)) :
    Recovered p.x q.x p.surface q.surface r p.fields q.fields :=
  ordered (of_nonoscillatory (reduced p).regular (reduced q).regular (local_order hf hg))
    hM hL l hl hu d hx hy

end StellarReconstruction.AdSData
