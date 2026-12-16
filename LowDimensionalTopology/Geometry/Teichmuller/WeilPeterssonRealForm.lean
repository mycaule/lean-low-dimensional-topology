module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonBilinearForm
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonRealCoefficients
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Tactic.FinCases

/-!
# Real WP fibre forms with the English normalization
Real scalar forms on the original tangent carrier. Continuous fibres and smooth
fixed coordinate evaluations do not assert a global smooth Riemannian bundle.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "E" => Fin (3*g-3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  hΓ hfree hp
local notation "H" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree
local notation "coord" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree

/-- Actual inverse-coordinate evaluations of this fundamental form are smooth
under the named analytic input; this is a finite-chart consumer only. -/
theorem contDiffOn_nativeWeilPeterssonFundamentalForm_of_localSmoothness
    (a : TeichmullerSpace.{0,0} R) (v w : E) :
    letI := C
    ContDiffOn ℝ ∞ (fun t => let q := (chart a).symm t
      nativeWeilPeterssonFundamentalForm R hp hg hgenus hΓ hfree q
        ![(coord q).symm v, (coord q).symm w]) (chart a).target := by
  let := C
  apply (contDiffOn_nativeWeilPeterssonRealCoordinatePairing_of_localSmoothness
    R hp hg hgenus hΓ hfree a (Complex.I • v) w).congr
  intro t _
  rw [nativeWeilPeterssonFundamentalForm_eq_realBilinForm]
  change 2 * ((H _).inner ((coord _).symm w) (Complex.I • (coord _).symm v)).re =
    2 * ((H _).inner ((coord _).symm w) ((coord _).symm (Complex.I • v))).re
  rw [map_smul]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
