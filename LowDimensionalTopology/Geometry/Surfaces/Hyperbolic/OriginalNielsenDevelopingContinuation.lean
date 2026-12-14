module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingUniversalCover
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingContinuation

/-! The original public developing API, now supplied by the shared proof on
the actual original double. Full mathematical contracts are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
theorem OriginalGeodesicBoundaryInput.doubleDeveloping_partialLift_endpoint
    {a b : ℝ} (hab : a < b) (Γ : Ioo a b → input.doubleUniversalCover.space)
    (K : NNReal) (γ : ℝ → ℍ) (hγ : ContinuousAt γ b) :
    letI := input.doubleUniversalCover.topology
    Continuous Γ → LipschitzWith K (input.doubleDevelopingMap ∘ Γ) →
      (∀ t : Ioo a b, input.doubleDevelopingMap (Γ t) = γ t.val) →
      ∃ c : input.doubleUniversalCover.space,
        input.doubleDevelopingMap c = γ b ∧ Tendsto Γ atTop (𝓝 c) :=
  input.developingAtlasData.developing_partialLift_endpoint hab Γ K γ hγ
end LowDimensionalTopology.Geometry.Surfaces
