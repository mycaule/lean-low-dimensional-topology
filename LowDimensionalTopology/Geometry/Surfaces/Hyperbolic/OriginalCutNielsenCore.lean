/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutStabilizerNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutStabilizerFiniteGeneration
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompactConvexRegionCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNielsenCore
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreRegularOpen
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCutChambers

/-! The actual chosen lift of an arbitrary finite-area simple geodesic cut is
exactly the open Nielsen core of its exact original stabilizer. Neither pants
topology nor any prescribed number of intrinsic cuffs is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

section CompactCut

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)

include hL hgeo hP

/-- The actual selected original disc lift is regular open, in its original
disc topology, before any core identification. -/
theorem HyperbolicSurfaceModel.geodesicComplement_discLift_regular :
    interior (closure (connectedComponentIn (M.discCover ⁻¹' P) s.val)) =
      connectedComponentIn (M.discCover ⁻¹' P) s.val := by
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  rw [← pantsNielsenExtensionModel_preimage_closure_kernel M P s,
    ← N.discCover_covering.isOpenMap.preimage_interior_eq_interior_preimage
      N.discCover_covering.continuous,
    M.geodesicComplement_kernel_regular L hL hgeo P hP s,
    pantsNielsenExtensionModel_preimage_kernel]

omit hgeo in
/-- The entire intrinsic frontier, not merely selected cuff points, lies in
the same exact group's genuine closed Nielsen core. -/
theorem HyperbolicSurfaceModel.geodesicComplement_closedLift_frontier_subset_core
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hNE : IsNonElementary (pantsNielsenStabilizer M P s)) :
    frontier (closure (connectedComponentIn (M.discCover ⁻¹' P) s.val)) ⊆
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup
        (pantsNielsenExtensionModel M P s)) hNE) := by
  let N := pantsNielsenExtensionModel M P s
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  have hgeo' : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T := by
    intro T hT
    obtain ⟨q, _hq, htrace⟩ := hgeo T hT
    exact ⟨q, htrace⟩
  have hreg : interior (closure C) = C := M.geodesicComplement_discLift_regular L hL hgeo' P hP s
  have hCo : IsOpen C := hreg ▸ isOpen_interior
  have hfront : frontier (closure C) = frontier C := by
    simp only [frontier, closure_closure, hreg, hCo.interior_eq]
  let W := M.geodesicComplementCutCompletion L hL hgeo' P hP s
  obtain ⟨n, q, _hq, _hinj, _hpair, hcensus⟩ :=
    M.finiteCut_kernel_simple_geodesic_census L hL hdis hgeo P hP s W
  intro z hz
  have hzC : z ∈ frontier C := hfront ▸ hz
  have hzK : N.discCover z ∈ frontier (pantsNielsenKernel M P s) :=
    (Set.ext_iff.mp (pantsNielsenExtensionModel_preimage_frontier_kernel M P s) z).mpr hzC
  rw [← hcensus] at hzK
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzK
  apply (Set.ext_iff.mp (N.preimage_modelConvexCore hNE) z).mp
  exact (q i).trace_subset_modelConvexCore hNE hi

omit hgeo in
/-- The literal closed chosen-lift carrier of every actual compact finite
cut is the whole genuine closed Nielsen core of its exact original group. -/
theorem HyperbolicSurfaceModel.closedLift_eq_closedCore_of_kernel_area
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (ha : letI : MeasurableSpace (PantsNielsenExtension M P s) := borel _
      letI : BorelSpace (PantsNielsenExtension M P s) := ⟨rfl⟩
      (pantsNielsenExtensionModel M P s).areaMeasure (closure (pantsNielsenKernel M P s)) < ⊤)
    (hNE : IsNonElementary (pantsNielsenStabilizer M P s)) :
    closure (connectedComponentIn (M.discCover ⁻¹' P) s.val) =
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup
        (pantsNielsenExtensionModel M P s)) hNE) := by
  let N := pantsNielsenExtensionModel M P s
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  have hgeo' : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T := by
    intro T hT
    obtain ⟨q, _hq, htrace⟩ := hgeo T hT
    exact ⟨q, htrace⟩
  have hreg : interior (closure C) = C := M.geodesicComplement_discLift_regular L hL hgeo' P hP s
  have hclosedreg : closure (interior (closure C)) = closure C := by rw [hreg]
  have hne : (interior (closure C)).Nonempty := by
    rw [hreg]
    exact ⟨s.val, mem_connectedComponentIn s.property⟩
  let : MulAction N.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain N.group N.invariant)
  apply N.finite_area_convex_region_eq_closedCore hNE (closure C) hclosedreg hne
  · intro g z hz
    have hzK : N.discCover z ∈ closure (pantsNielsenKernel M P s) :=
      (Set.ext_iff.mp (pantsNielsenExtensionModel_preimage_closure_kernel M P s) z).mpr hz
    apply (Set.ext_iff.mp (pantsNielsenExtensionModel_preimage_closure_kernel M P s) (g • z)).mp
    change N.discCover (g • z) ∈ closure (pantsNielsenKernel M P s)
    rwa [N.discCover_smul]
  · rw [hreg]
    have hc : DiscHConvex (discFiniteHomeomorph '' C) :=
      M.disc_geodesicComplement_component_convex L hgeo' P hP s
    have he : extendedDiscPoint '' (discFiniteHomeomorph '' C) = Subtype.val '' C := by
      ext p
      constructor
      · rintro ⟨w, ⟨u, hu, hew⟩, hp⟩
        refine ⟨u, hu, ?_⟩
        exact (discFiniteChart_coe u).symm.trans ((congrArg extendedDiscPoint hew).trans hp)
      · rintro ⟨u, hu, rfl⟩
        exact ⟨discFiniteHomeomorph u, ⟨u, hu, rfl⟩, discFiniteChart_coe u⟩
    rw [← he]
    exact ((originalHyperbolicDiscGroup N).asFuchsianDisc.hyperbolicallyConvex_disc rfl _).mpr hc
  · exact M.geodesicComplement_closedLift_frontier_subset_core L hL P hP s hdis hgeo hNE
  · rw [pantsNielsenExtensionModel_image_closure_component]
    exact ha

omit hgeo in
/-- The compact-closure case has finite area by local finiteness of the metric. -/
theorem HyperbolicSurfaceModel.geodesicComplement_closedLift_eq_closedCore
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : IsCompact (closure P))
    (hNE : IsNonElementary (pantsNielsenStabilizer M P s)) :
    closure (connectedComponentIn (M.discCover ⁻¹' P) s.val) =
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup
        (pantsNielsenExtensionModel M P s)) hNE) := by
  apply M.closedLift_eq_closedCore_of_kernel_area L hL P hP s hdis hgeo _ hNE
  · let : MeasurableSpace (PantsNielsenExtension M P s) := borel _
    let : BorelSpace (PantsNielsenExtension M P s) := ⟨rfl⟩
    apply (pantsNielsenExtensionModel M P s).areaMeasure_compact_lt_top
    exact M.geodesicComplement_kernel_closure_isCompact P s L hL hdis hgeo hP hcompact

omit hgeo in
/-- The original open kernel itself, on the unchanged exact-stabilizer
quotient carrier, is exactly the projected actual open Nielsen core. -/
theorem HyperbolicSurfaceModel.kernel_eq_openCore_of_closedLift
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (hNE : IsNonElementary (pantsNielsenStabilizer M P s))
    (he : closure (connectedComponentIn (M.discCover ⁻¹' P) s.val) =
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup
        (pantsNielsenExtensionModel M P s)) hNE)) :
    pantsNielsenKernel M P s =
      threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE := by
  let N := pantsNielsenExtensionModel M P s
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  have hreg : interior (closure C) = C := M.geodesicComplement_discLift_regular L hL hgeo P hP s
  have hcore : C = fuchsianNielsenCore (originalHyperbolicDiscGroup N) hNE := by
    rw [← hreg, he]
    exact fuchsianNielsenCore_interior_closure (originalHyperbolicDiscGroup N) hNE
  rw [← pantsNielsenExtensionModel_component_image M P s]
  change N.discCover '' C = _
  rw [hcore]
  rfl

omit hgeo in
/-- Compact pieces recover the original open-kernel identification. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_eq_openCore
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : IsCompact (closure P))
    (hNE : IsNonElementary (pantsNielsenStabilizer M P s)) :
    pantsNielsenKernel M P s =
      threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE := by
  exact M.kernel_eq_openCore_of_closedLift L hL P hP s (fun T hT => by
    obtain ⟨q, _, ht⟩ := hgeo T hT
    exact ⟨q, ht⟩) hNE
    (M.geodesicComplement_closedLift_eq_closedCore L hL P hP s hdis hgeo hcompact hNE)

end CompactCut

/-- On the original closed surface, the original genus and actual finite
cut produce a finitely generated non-elementary exact stabilizer together
with both whole closed-lift and whole open-kernel core identifications. -/
theorem HyperbolicSurfaceModel.geodesicComplement_exists_nielsenCore_geometry
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ∃ hNE : IsNonElementary (pantsNielsenStabilizer M P s),
      (pantsNielsenStabilizer M P s).FG ∧
      closure (connectedComponentIn (M.discCover ⁻¹' P) s.val) =
        closure (fuchsianNielsenCore (originalHyperbolicDiscGroup
          (pantsNielsenExtensionModel M P s)) hNE) ∧
      pantsNielsenKernel M P s =
        threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE := by
  let := R.compactSpace
  have hcompact : IsCompact (closure P) := isClosed_closure.isCompact
  let hNE := M.geodesicComplement_stabilizer_nonElementary hg hgenus L hL hdis hgeo P hP s
  exact ⟨hNE, M.geodesicComplement_stabilizer_fg L hL hdis hgeo P hP s hcompact,
    M.geodesicComplement_closedLift_eq_closedCore L hL P hP s hdis hgeo hcompact hNE,
    M.geodesicComplement_kernel_eq_openCore L hL P hP s hdis hgeo hcompact hNE⟩

end LowDimensionalTopology.Geometry.Surfaces
