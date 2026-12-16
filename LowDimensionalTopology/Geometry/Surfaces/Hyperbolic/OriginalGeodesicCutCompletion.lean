/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutLiftConvexity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion

/-! Construct the genuine Hubbard metric completion of each actual
component of a finite original geodesic cut. Convexity, openness and path
connectedness are proved from the original cut, before any pants
classification. The original topology and all-rectifiable BV length
infimum are retained by the constructed completion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- In the exact original stabilizer quotient, the full native preimage
of the actual kernel is the same convex chosen component. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_preimage_hConvex
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s) := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let y : M.halfPlaneCover ⁻¹' P := ⟨E.symm s.val, by
    change M.discCover (E (E.symm s.val)) ∈ P
    rw [E.apply_symm_apply]
    exact s.property⟩
  have himage : E '' (M.halfPlaneCover ⁻¹' P) = M.discCover ⁻¹' P := by
    change E '' (E ⁻¹' (M.discCover ⁻¹' P)) = M.discCover ⁻¹' P
    exact E.image_preimage _
  have hcomponent : E '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val =
      connectedComponentIn (M.discCover ⁻¹' P) s.val := by
    rw [E.image_connectedComponentIn y.property, himage]
    change connectedComponentIn (M.discCover ⁻¹' P) (E (E.symm s.val)) = _
    rw [E.apply_symm_apply]
  have hpre : E ⁻¹' connectedComponentIn (M.discCover ⁻¹' P) s.val =
      connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val := by
    rw [← hcomponent]
    ext u
    exact E.injective.mem_set_image
  change HConvex (E ⁻¹' ((pantsNielsenExtensionModel M P s).discCover ⁻¹'
    pantsNielsenKernel M P s))
  rw [pantsNielsenExtensionModel_preimage_kernel, hpre]
  exact M.halfPlane_geodesicComplement_component_hConvex L hgeo P hP y

/-- Each actual component of a finite original geodesic cut is open and
path connected in the same original topology. -/
theorem HyperbolicSurfaceModel.geodesicComplement_open_pathConnected
    (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) :
    IsOpen P ∧ IsPathConnected P := by
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hcompact : IsCompact (⋃₀ L) := hL.isCompact_sUnion (by
    intro C hC
    obtain ⟨q, rfl⟩ := hgeo C hC
    rw [← q.periodic.image_Icc zero_lt_one (0 : ℝ)]
    exact isCompact_Icc.image q.continuous)
  obtain ⟨x, hx, rfl⟩ := hP
  have hopen : IsOpen (connectedComponentIn (⋃₀ L)ᶜ x) := hcompact.isClosed.isOpen_compl.connectedComponentIn
  exact ⟨hopen, hopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)⟩

/-- The same literal closed-lift quotient is a genuine metric completion
of the original complementary piece, with its original topology and full
BV path-length infimum. No pants, convexity or completion certificate is
required from the caller. -/
def HyperbolicSurfaceModel.geodesicComplementCutCompletion
    (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    HubbardCutCompletion M P s :=
  let h := M.geodesicComplement_open_pathConnected L hL hgeo P hP
  hubbardConvexCutCompletion M P s h.1 h.2
    (M.geodesicComplement_kernel_preimage_hConvex L hgeo P hP s)

end LowDimensionalTopology.Geometry.Surfaces
