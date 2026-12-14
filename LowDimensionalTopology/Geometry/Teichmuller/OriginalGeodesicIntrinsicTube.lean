module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicIntrinsicLiftDistance
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicTwistCollarMetric
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicSmallTwistCollar

/-!
# Original intrinsic geodesic tubes and their lifted angular strips

The proved full rectifiable-distance formula supplies the covering-distance
input for the existing actual original geodesic tube and small-collar results.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist

open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The given intrinsic radial tube equals the image of the normalized open
angular strip in the same prescribed covering coordinates. -/
theorem originalGeodesic_metricTube_eq_normalizedAngularImage
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (Fuchsian.hLogDilationSL s)) :
    ∀ a : ℝ, 0 < a →
      q.tubularNeighborhood a =
        LiZhongQC.adjustProjection M.halfPlaneCover Q ''
          hypercyclicStrip (hypercyclicWidthAngle a) :=
  givenOriginalGeodesic_metricTube_eq_normalizedAngularImage
    R q hp A Q s hs hAΓ hcov hQA (originalGeodesicIntrinsicLiftDistance q Q)

/-- A single-traversal original geodesic has a small intrinsic annulus and the
actual connected lifted component through its normalized axis. -/
theorem originalGeodesic_exists_small_intrinsic_collar
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hcircle : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (A Q : Deck) (s : ℝ) (hs : 0 < s) (_hAΓ : A ∈ Γ)
      (_hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
      (_hQA : realSLMobius (Q * A * Q⁻¹) =
        realSLMobius (Fuchsian.hLogDilationSL s)),
      let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
      let θ := canonicalBandWidth s hs
      ∃ a : ℝ, 0 < a ∧ hypercyclicWidthAngle a = (θ : ℝ) ∧
        q.tubularNeighborhood a = pQ '' hypercyclicStrip (θ : ℝ) ∧
        hypercyclicStrip (θ : ℝ) =
          connectedComponentIn (pQ ⁻¹' q.tubularNeighborhood a) UpperHalfPlane.I ∧
        Nonempty (q.tubularNeighborhood a ≃ₜ
          AddCircle (2 * s) × Set.Ioo (-Real.tan (θ : ℝ)) (Real.tan (θ : ℝ))) := by
  obtain ⟨A, Q, s, hs, hAΓ, hcov, hQA, hcollar⟩ :=
    originalGeodesic_exists_small_intrinsic_twist_collar R q hp hcircle
  exact ⟨A, Q, s, hs, hAΓ, hcov, hQA, hcollar (originalGeodesicIntrinsicLiftDistance q Q)⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
