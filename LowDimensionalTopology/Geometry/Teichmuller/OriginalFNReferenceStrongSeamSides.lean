/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRelativeSeamCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceBoundarySides
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAmbientPantsComparison

/-! Both strong side equivalences for the actual reference pairing.
Regularity is proved for the original intrinsic kernels; the analytic
sheet and both sector facts use the same original projections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)

/-- The actual original intrinsic kernel is regular open. -/
theorem OriginalFNRealization.reference_kernel_regular (a : Fin (2 * g - 2)) :
    interior (closure (D.pants a).kernel) = (D.pants a).kernel := by
  let L := range (fun j => range (D.cuff j).curve)
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, he⟩ := D.decomposing.exists_geodesic hC
    exact ⟨q, he⟩
  exact M.geodesicComplement_kernel_regular L (finite_range _) hgeo
    (D.component a).val (D.component a).property (D.pants a).seed

/-- Any actual same-projection reference sheet has both true side laws,
including the two distinct copies of a self-glued pants boundary. -/
theorem OriginalFNRealization.reference_germ_strong_sides
    (j : Fin (3 * g - 3))
    (z : range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve)
    (E : OpenPartialHomeomorph (D.pants (inc.copy (j, 0)).1).Extension
      (D.pants (inc.copy (j, 1)).1).Extension)
    (hz : z.val ∈ E.source) (hpoint : E z.val = (D.referenceCuffBoundaryMap j z).val)
    (hsquare : ∀ x ∈ E.source, (D.pants (inc.copy (j, 1)).1).projection (E x) =
      (D.pants (inc.copy (j, 0)).1).projection x) :
    ∀ᶠ x in 𝓝 z.val,
      (x ∈ (D.pants (inc.copy (j, 0)).1).kernel ↔
        E x ∉ closure (D.pants (inc.copy (j, 1)).1).kernel) ∧
      (x ∉ closure (D.pants (inc.copy (j, 0)).1).kernel ↔
        E x ∈ (D.pants (inc.copy (j, 1)).1).kernel) := by
  apply two_regular_regions_seam_sides E _ _
    (D.reference_kernel_regular _) (D.pants _).kernel_isHyperbolicPairOfPants.1
    (D.reference_kernel_regular _) z.val hz
  · exact D.reference_germ_interior_exterior j z E hz hpoint hsquare
  · exact D.reference_germ_closed_sectors_cover j z E hz hpoint hsquare

/-- The SAME actual analytic reference sheet has both side equivalences
and agrees locally with the prescribed original boundary homeomorphism.
No side law, tiling, or comparison sheet is supplied as an assumption. -/
theorem OriginalFNRealization.exists_reference_analytic_strong_boundary_germ
    (j : Fin (3 * g - 3))
    (z : range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve) :
    ∃ E : OpenPartialHomeomorph (D.pants (inc.copy (j, 0)).1).Extension
        (D.pants (inc.copy (j, 1)).1).Extension,
      z.val ∈ E.source ∧ E z.val = (D.referenceCuffBoundaryMap j z).val ∧
      (∀ x ∈ E.source, (D.pants (inc.copy (j, 1)).1).projection (E x) =
        (D.pants (inc.copy (j, 0)).1).projection x) ∧
      RiemannAnalyticMap
        ((D.pants (inc.copy (j, 0)).1).riemannSurface.toRiemannAtlas.liftLocalHomeomorph
          (Subtype.val : E.source → _) E.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        (D.pants (inc.copy (j, 1)).1).riemannSurface.toRiemannAtlas
        (fun x : E.source => E x.val) ∧
      (∀ᶠ w in 𝓝 z, w.val ∈ E.source ∧ E w.val = (D.referenceCuffBoundaryMap j w).val) ∧
      (∀ᶠ x in 𝓝 z.val,
        (x ∈ (D.pants (inc.copy (j, 0)).1).kernel ↔
          E x ∉ closure (D.pants (inc.copy (j, 1)).1).kernel) ∧
        (x ∉ closure (D.pants (inc.copy (j, 0)).1).kernel ↔
          E x ∈ (D.pants (inc.copy (j, 1)).1).kernel)) := by
  obtain ⟨E, hz, hpoint, hsquare, ha, hboundary⟩ :=
    D.exists_reference_analytic_boundary_germ j z
  exact ⟨E, hz, hpoint, hsquare, ha, hboundary,
    D.reference_germ_strong_sides j z E hz hpoint hsquare⟩

end LowDimensionalTopology.Geometry.Teichmuller
