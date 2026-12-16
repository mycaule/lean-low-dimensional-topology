module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# Integral presentations of real Weil–Petersson tensors

The surface variable is separate from the parameter manifold. The measure is
hyperbolic area, and the coefficient map represents harmonic Beltrami tangents.
This definition records the literal integral; it imposes no metric scaling law.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold

universe uE uH uP uS

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H]

/-- A real-linear harmonic Beltrami representation, together with the actual
hyperbolic area and integrability of every mixed Petersson density. -/
structure BeltramiPresentation (I : ModelWithCorners ℝ E H)
    (P : Type uP) [TopologicalSpace P] [ChartedSpace H P]
    (S : Type uS) [MeasurableSpace S] where
  area : P → Measure S
  coefficient : (p : P) → TangentSpace I p →ₗ[ℝ] (S → ℂ)
  integrable : ∀ p v w,
    Integrable (fun z => coefficient p v z * conj (coefficient p w z)) (area p)

namespace BeltramiPresentation

variable {I : ModelWithCorners ℝ E H}
  {P : Type uP} [TopologicalSpace P] [ChartedSpace H P]
  {S : Type uS} [MeasurableSpace S]

/-- The complex Petersson pairing on the represented tangents. -/
def pairing (B : BeltramiPresentation I P S) (p : P)
    (v w : TangentSpace I p) : ℂ :=
  ∫ z, B.coefficient p v z * conj (B.coefficient p w z) ∂B.area p

/-- The real Riemannian tensor is the real part of the Petersson integral. -/
def realTensor (B : BeltramiPresentation I P S) (p : P)
    (v w : TangentSpace I p) : ℝ := (B.pairing p v w).re

theorem pairing_conj (B : BeltramiPresentation I P S) (p : P)
    (v w : TangentSpace I p) : conj (B.pairing p v w) = B.pairing p w v := by
  rw [pairing, pairing, ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [map_mul, Complex.conj_conj]
    ring

theorem realTensor_symm (B : BeltramiPresentation I P S) (p : P)
    (v w : TangentSpace I p) : B.realTensor p v w = B.realTensor p w v := by
  have h := congrArg Complex.re (B.pairing_conj p v w)
  simpa only [realTensor, Complex.conj_re] using h

end BeltramiPresentation

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold
