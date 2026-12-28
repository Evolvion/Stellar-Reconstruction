import StellarReconstruction.Layer

/-! On a smooth surface phase choose the state (h,v,d,P), with d = a r²,
P = 4πr²p and g = E/v. The stellar state equation is F + g • G.
The coefficient of its Riccati flow is K₀ - 2g. -/

noncomputable section
namespace StellarReconstruction.Fluid

abbrev State := ℝ × ℝ × ℝ × ℝ
def F (x : State) : State :=
  (-x.1 * x.2.1 + x.2.2.2, (x.1 + x.2.1) * x.2.1 - 3*x.2.2.2 - 3*x.2.2.1,
    -2*x.1*x.2.2.1, (x.2.1 - 2*x.1) * x.2.2.2)
def G (x : State) : State := (x.2.1, -x.2.1, 0, x.2.1 ^ 2)
def K₀ (x : State) : ℝ := 3 * (x.1 + x.2.1) - 6 * (x.2.2.2 + x.2.2.1) / x.2.1

theorem continuous_F : Continuous F := by unfold F; fun_prop
theorem continuous_G : Continuous G := by unfold G; fun_prop

end StellarReconstruction.Fluid
