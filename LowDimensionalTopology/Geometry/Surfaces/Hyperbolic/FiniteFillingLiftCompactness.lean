module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.InjectiveLiftLocalCompactness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingLiftInjective
public import Mathlib.Topology.Homotopy.Lifting

/-! Compact actual filling chambers and finitely many original complementary pieces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Finite intersecting actual simple geodesic cuts have finitely many
original complementary components. No disjointness premise occurs. -/
theorem HyperbolicSurfaceModel.finite_intersecting_geodesicComplementComponents
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C) :
    (geodesicComplementComponents (L : Set (Set X))).Finite := by
  classical
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hK : IsCompact (⋃₀ (L : Set (Set X))) := L.finite_toSet.isCompact_sUnion (by
    intro C hC
    obtain ⟨q, _hq, rfl⟩ := hgeo C hC
    exact q.isCompact_trace)
  apply Auxiliary.finite_complement_components_of_compact_locally_finite hK hK.isClosed
  intro x _hx
  obtain ⟨W, hW, hxW, F, hF, hcover⟩ := M.finite_geodesic_local_lift_sectors L hgeo x
  let G := F.image (fun S => M.halfPlaneCover '' S)
  refine ⟨W, hW, hxW, G, ?_, ?_⟩
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    exact (hF S hS).1.image M.halfPlaneCover M.halfPlaneCover_covering.continuous.continuousOn
  · have hG : (⋃ A ∈ G, A) = ⋃ S ∈ F, M.halfPlaneCover '' S := by
      ext a
      simp only [G, mem_iUnion, Finset.mem_image]
      aesop
    exact hG.trans hcover

/-- Every actual lift of a filling complementary component has compact
closure in the original hyperbolic covering plane. -/
theorem HyperbolicSurfaceModel.isCompact_closure_filling_lift_component
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hno : ∀ c : EssentialSimpleCircle X, ¬ range c.val ⊆ (⋃₀ (L : Set (Set X)))ᶜ)
    (z : M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ) :
    IsCompact (closure (connectedComponentIn
      (M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ) z.val)) := by
  apply M.isCompact_closure_lift_component_of_local_sectors R (⋃₀ (L : Set (Set X)))
    (M.finite_geodesic_local_lift_sectors L hgeo) z
  exact M.injOn_filling_lift_component (L : Set (Set X))
    (fun C hC => by obtain ⟨q, _hq, ht⟩ := hgeo C hC; exact ⟨q, ht⟩) hno z

/-- A chosen component over a path-connected original set projects onto
that entire original set, using actual covering path lifting. -/
theorem HyperbolicSurfaceModel.halfPlaneCover_component_image
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsPathConnected P)
    (z : M.halfPlaneCover ⁻¹' P) :
    M.halfPlaneCover '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val = P := by
  let := isPathConnected_iff_pathConnectedSpace.mp hP
  have hs := IsCoveringMap.comp_subtypeVal_pathComponent_surjective
    (M.halfPlaneCover_covering.restrictPreimage P) z
  apply Subset.antisymm
  · rintro y ⟨u, hu, rfl⟩
    exact connectedComponentIn_subset (M.halfPlaneCover ⁻¹' P) z.val hu
  · intro y hy
    obtain ⟨v, hv⟩ := hs ⟨y, hy⟩
    refine ⟨v.val.val, ?_, congrArg Subtype.val hv⟩
    rw [connectedComponentIn_eq_image z.property]
    exact ⟨v.val, pathComponent_subset_component z v.property, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
