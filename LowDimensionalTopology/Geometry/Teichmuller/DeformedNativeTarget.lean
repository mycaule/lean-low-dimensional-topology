module

public import LowDimensionalTopology.Geometry.Teichmuller.DeformedNativeSurface
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedCompactUniformization
public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarkingSurjectivity
public import LowDimensionalTopology.Geometry.Teichmuller.BasePointHarmonicTangent
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannStandardModels

/-!
# The actual deformed compact surface as a native harmonic target

The source target and marking are chosen from the existing proved normalized
deformation. Its carrier, topology, complete original complex chart set, covering
projection and exact deformed matrix group are retained. The charted-space
round trip is handled by genuine all-chart analyticity, not equality of chartAt
choices. Native harmonic spaces keep their existing L-infinity subspace norm.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami

universe u

variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (ν : Ball Γ)

variable (hg : 1 < g)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

/-- Genuine coordinates on the unchanged harmonic subspace of the actual
native deformed surface, using its original coefficient norm. -/
def deformedHarmonicCoordinates :
    NativePetersson.Harmonic (deformedNativeSurface R hgenus hΓ hp ν) P
      (deformedTargetCover R hgenus hΓ hp ν)
      (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF ≃L[ℂ]
        (Fin (3 * g - 3) → ℂ) :=
  (NativePetersson.harmonicDerivativeEquiv (deformedNativeSurface R hgenus hΓ hp ν) P
    (deformedTargetCover R hgenus hΓ hp ν)
    (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF (deformedGroup_spec hΓ ν).1).trans
      (deformedWeightedCoordinates R hg hgenus hΓ hp ν)

/-- At the actual deformed surface's identity marking, the actual native
tangent fibre has its literal harmonic representatives. All group/cover/genus
facts are supplied by the proved deformation rather than new fields. -/
def deformedBaseTangentHarmonicEquiv :
    let RY := deformedNativeSurface R hgenus hΓ hp ν
    let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
    let hU := deformedNativeSurface_uniformization R hgenus hΓ hp ν
    let hfree := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
    letI := TeichmullerSpace.canonicalComplexChartedSpace RY hg hY
      (deformedGroup_spec hΓ ν).1 hfree hU
    TangentSpace 𝓘(ℂ, Fin (3 * g - 3) → ℂ) (TeichmullerSpace.basePoint RY) ≃L[ℂ]
      NativePetersson.Harmonic RY P (deformedTargetCover R hgenus hΓ hp ν) hU F hF :=
  TeichmullerSpace.baseTangentHarmonicEquiv (deformedNativeSurface R hgenus hΓ hp ν) hg
    (deformedNativeSurface_hasGenus R hgenus hΓ hp ν) (deformedGroup_spec hΓ ν).1
    (deformedNativeSurface_actsFreely R hgenus hΓ hp ν)
    (deformedNativeSurface_uniformization R hgenus hΓ hp ν) P F hF

include hg in
/-- The original coefficient projection on the actual deformed surface's
identity tangent has exactly its original harmonic part as representative. -/
theorem deformedBaseTangentHarmonicEquiv_derivative
    (μ : Space (deformedGroup hΓ ν)) :
    let RY := deformedNativeSurface R hgenus hΓ hp ν
    let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
    let hU := deformedNativeSurface_uniformization R hgenus hΓ hp ν
    let hfree := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
    letI := TeichmullerSpace.canonicalComplexChartedSpace RY hg hY
      (deformedGroup_spec hΓ ν).1 hfree hU
    deformedBaseTangentHarmonicEquiv R hgenus hΓ hp ν hg P F hF
        (mfderiv 𝓘(ℂ, Space (deformedGroup hΓ ν)) 𝓘(ℂ, Fin (3 * g - 3) → ℂ)
          (TeichmullerSpace.baseCoefficientProjection RY hg hY
            (deformedGroup_spec hΓ ν).1 hfree hU) 0 μ) =
      (⟨NativePetersson.harmonicProjection RY P
          (deformedTargetCover R hgenus hΓ hp ν) hU F hF μ, ⟨μ, rfl⟩⟩ :
        NativePetersson.Harmonic RY P (deformedTargetCover R hgenus hΓ hp ν) hU F hF) := by
  exact TeichmullerSpace.baseTangentHarmonicEquiv_derivative
    (deformedNativeSurface R hgenus hΓ hp ν) hg
    (deformedNativeSurface_hasGenus R hgenus hΓ hp ν) (deformedGroup_spec hΓ ν).1
    (deformedNativeSurface_actsFreely R hgenus hΓ hp ν)
    (deformedNativeSurface_uniformization R hgenus hΓ hp ν) P F hF μ

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
