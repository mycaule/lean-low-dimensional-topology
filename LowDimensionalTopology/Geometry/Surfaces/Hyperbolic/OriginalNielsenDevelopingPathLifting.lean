module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingContinuation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingPathLifting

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
theorem OriginalGeodesicBoundaryInput.doubleDeveloping_lift_lipschitz_curve
    (γ : ℝ → ℍ) (K : NNReal) (hspeed : LipschitzWith K γ)
    (c₀ : input.doubleUniversalCover.space) (h₀ : input.doubleDevelopingMap c₀ = γ 0) :
    letI := input.doubleUniversalCover.topology
    ∃ Γ : C(I, input.doubleUniversalCover.space),
      input.doubleDevelopingMap ∘ Γ = (fun t : I => γ t.val) ∧ Γ 0 = c₀ :=
  input.developingAtlasData.developing_lift_lipschitz_curve γ K hspeed c₀ h₀
end LowDimensionalTopology.Geometry.Surfaces
