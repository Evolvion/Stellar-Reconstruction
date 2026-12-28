import StellarReconstruction.AdSTransport

/-! Common notation for the surface estimate on [0,b], using solutions on
a longer interval [0,d]. All derivatives in the Riccati flow hold a.e. -/

noncomputable section
namespace StellarReconstruction.Layer

open Set MeasureTheory Filter Sampling Attenuation RadiusLaws

def cumulative (g : ℝ → ℝ) (z : ℝ) := ∫ u in (0 : ℝ)..z, g u

def exponent (K y w : ℝ → ℝ) (ν z : ℝ) :=
  2 * ν * z - ∫ u in (0 : ℝ)..z, y u + w u - K u

def source (K L y w : ℝ → ℝ) (ν z : ℝ) :=
  Real.exp (exponent K y w ν z) * (K z - L z) * w z

def endpoint (K y w : ℝ → ℝ) (ν b : ℝ) :=
  Real.exp (exponent K y w ν b) * (y b - w b)

structure Material (g : ℝ → ℝ) (b : ℝ) : Prop where
  length : 0 < b
  cont : ContinuousOn g (Icc 0 b)
  nonneg : ∀ z ∈ Icc 0 b, 0 ≤ g z
  mass : ∀ z ∈ Ioc 0 b, 0 < cumulative g z

structure LayerData (g K L : ℝ → ℝ) (b d C : ℝ) : Prop extends Material g b where
  margin : b < d
  const_pos : 0 < C
  bound : ∀ z ∈ Icc 0 d, |K z| ≤ C ∧ |L z| ≤ C
  profile : ∀ z ∈ Icc 0 b, g z ≤ C
  gap : ∀ z ∈ Icc 0 b, |K z - L z - 2 * g z| ≤ C * cumulative g z

structure Pair (K L y w : ℝ → ℝ) (ν d : ℝ) : Prop where
  left : Riccati K (ν ^ 2) 0 d y
  right : Riccati L (ν ^ 2) 0 d w
  pos : ∀ z ∈ Icc 0 d, 0 < y z ∧ 0 < w z

end StellarReconstruction.Layer
