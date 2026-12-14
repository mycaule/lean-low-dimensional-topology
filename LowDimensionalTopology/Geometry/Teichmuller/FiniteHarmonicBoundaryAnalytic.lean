module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteHarmonicNormalization
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicSolutionAnalytic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# The actual finite harmonic boundary values near the origin

Restriction of the proved complexified normalized solution to its real
parameter diagonal gives real analyticity at every fixed boundary point.
The native identification is the original normalized-map identity, with
the same coefficient and the same finite harmonic frame throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane ComplexConjugate ContDiff

namespace TakhtajanTeo

open LiZhongQC

/-- Each fixed spatial evaluation of the finite harmonic solution is real
analytic at the origin on the physical parameter diagonal. -/
theorem finiteHarmonicComplexCoefficient_solution_diagonal_analyticAt_zero
    {d : ℕ} (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (z : ℂ) :
    AnalyticAt ℝ
      (fun t : Fin d → ℂ => normalizedSolution
        (finiteHarmonicComplexCoefficient a (t, fun i => conj (t i))) z) 0 := by
  obtain ⟨r, hr, hregular⟩ := finiteHarmonicComplexCoefficient_solution_regular a φ ha
  have hsolution : AnalyticAt ℝ
      (fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q) z)
      (0 : (Fin d → ℂ) × (Fin d → ℂ)) :=
    ((hregular z).1 0 (Metric.mem_ball_self hr)).restrictScalars
  have hid : AnalyticAt ℝ (fun t : Fin d → ℂ => t) 0 := analyticAt_id
  have hconj : AnalyticAt ℝ (fun t : Fin d → ℂ => fun i => conj (t i)) 0 := by
    apply AnalyticAt.pi
    intro i
    exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_pi_iff.mp hid i)
  have hdiag := hid.prod hconj
  exact hsolution.comp_of_eq hdiag (by ext i <;> simp)

end TakhtajanTeo

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport LiZhongQC TakhtajanTeo

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ)

local notation "I" => Fin (3 * g - 3)
local notation "L" => weightedLinearBersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hp
local notation "a" => nativeWeilPeterssonHalfPlaneHarmonicFrame R hp hg hgenus hΓ
local notation "N" => nativeWeilPeterssonHarmonicParameter
  (Γ := Γ) (p := p) (g := g) R hp hg hgenus hΓ

/-- The real part of the original solution at a fixed real boundary point. -/
def nativeFiniteHarmonicBoundaryValue (t : I → ℂ) (x : ℝ) : ℝ :=
  (normalizedSolution
    (finiteHarmonicComplexCoefficient a (t, fun i => conj (t i))) x).re

/-- On the genuine harmonic coordinate domain this is precisely the real
boundary value of the original native normalized solution. -/
theorem nativeFiniteHarmonicBoundaryValue_eq_normalizedMap
    (t : I → ℂ) (ht : ‖(L).symm t‖ < 1 / 2) (x : ℝ) :
    nativeFiniteHarmonicBoundaryValue R hp hg hgenus hΓ t x =
      (normalizedMap (N t ht) x).re := by
  rw [nativeWeilPeterssonHarmonicParameter_normalizedMap]
  rfl

/-- The origin is the literal identity boundary map. -/
@[simp] theorem nativeFiniteHarmonicBoundaryValue_zero (x : ℝ) :
    nativeFiniteHarmonicBoundaryValue R hp hg hgenus hΓ 0 x = x := by
  have hz : finiteHarmonicComplexCoefficient a
      ((0 : I → ℂ), fun i => conj ((0 : I → ℂ) i)) = (0 : ℂ → ℂ) := by
    funext z
    simp [finiteHarmonicComplexCoefficient]
  simp only [nativeFiniteHarmonicBoundaryValue, hz, bB_l_normalizedSolution_zero,
    id_eq, Complex.ofReal_re]

/-- The same fixed boundary value is real analytic in all finite Bers
parameters at the origin. -/
theorem nativeFiniteHarmonicBoundaryValue_contDiffAt_zero (x : ℝ) :
    ContDiffAt ℝ ω (fun t => nativeFiniteHarmonicBoundaryValue R hp hg hgenus hΓ t x) 0 := by
  let φ : I → ℂ → ℂ := fun i z => (-1 / 2 : ℂ) *
    QuadraticBergman.uniformizedQuadratic R p
      (nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ i) z
  have ha : ∀ i, IsHarmonicU (a i) (φ i) :=
    nativeWeilPeterssonHalfPlaneHarmonicFrame_isHarmonicU R hp hg hgenus hΓ
  exact ((Complex.reCLM.analyticAt _).comp
    (finiteHarmonicComplexCoefficient_solution_diagonal_analyticAt_zero a φ ha x)).contDiffAt

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
