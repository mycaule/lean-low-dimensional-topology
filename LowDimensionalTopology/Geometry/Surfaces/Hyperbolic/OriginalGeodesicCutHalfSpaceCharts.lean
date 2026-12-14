/-
Copyright (c) 2026 gpt-lean-low-dimensional-topology contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology contributors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedRegionHalfSpaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutBoundaryLines
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutCompactness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutSurfaceTopology
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffPrimitiveProjection
public import LowDimensionalTopology.Geometry.Hyperbolic.Area.FiniteAreaIdealBoundary

/-!
# Actual half-space charts and finite CW type of geodesic cuts

The full native preimage of the exact stabilizer kernel is the same open
convex chosen component. Its genuine local line frontier therefore gives
regular one-sided germs. Actual covering branches and the literal closed-kernel
homeomorphism put a C0 half-space atlas on the original Hubbard cut.

When the original piece has compact ambient closure, its actual cut is compact
and the existing Moise triangulation gives genuine finite CW type. The original
geodesic-multicurve consumers derive single traversals internally. No pants
classification, local-chart certificate or CW-type certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

set_option backward.isDefEq.respectTransparency false in
/-- The actual full native kernel preimage is regular open because it is
the same nonempty open convex chosen lift. -/
theorem HyperbolicSurfaceModel.geodesicComplement_nativeKernel_regular
    (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    interior (closure ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M P s)) =
        (pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s := by
  let N := pantsNielsenExtensionModel M P s
  let C := N.halfPlaneCover ⁻¹' pantsNielsenKernel M P s
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo P hP
  have ho : IsOpen C := (isOpen_openLiftKernel M P s hopen).preimage N.halfPlaneCover_covering.continuous
  have hc : HConvex C := M.geodesicComplement_kernel_preimage_hConvex L hgeo P hP s
  have hn : C.Nonempty := by
    rw [show C = N.halfPlaneCover ⁻¹' pantsNielsenKernel M P s from rfl,
      pantsNielsenExtensionModel_halfPlane_preimage_kernel]
    refine ⟨discToHalfPlane (discFiniteHomeomorph s.val), mem_connectedComponentIn ?_⟩
    change M.discCover (discFiniteHomeomorph.symm
      (halfPlaneToDisc (discToHalfPlane (discFiniteHomeomorph s.val)))) ∈ P
    rw [halfPlaneToDisc_discToHalfPlane, discFiniteHomeomorph.symm_apply_apply]
    exact s.property
  apply cayleyHomeomorph.injective.image_injective
  rw [cayleyHomeomorph.image_interior, cayleyHomeomorph.image_closure]
  exact ((hConvex_iff_cayley_discHConvex C).mp hc).interior_closure_eq_of_isOpen
    (cayleyHomeomorph.isOpenMap C ho) (hn.image halfPlaneToDisc)

set_option backward.isDefEq.respectTransparency false in
/-- Genuine local line germs of the original finite cut hold in the full
native preimage of the same exact-stabilizer kernel. -/
theorem HyperbolicSurfaceModel.geodesicComplement_nativeKernel_line_germs
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ∀ u ∈ frontier ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M P s), ∃ N : HalfPlaneLine,
        ∀ᶠ v in 𝓝 u, v ∈ frontier ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
          pantsNielsenKernel M P s) ↔ v ∈ N.carrier := by
  rw [pantsNielsenExtensionModel_halfPlane_preimage_kernel]
  obtain ⟨x, _hx, rfl⟩ := hP
  have hs : discToHalfPlane (discFiniteHomeomorph s.val) ∈
      M.halfPlaneCover ⁻¹' connectedComponentIn (⋃₀ L)ᶜ x := by
    change M.discCover (discFiniteHomeomorph.symm
      (halfPlaneToDisc (discToHalfPlane (discFiniteHomeomorph s.val)))) ∈
        connectedComponentIn (⋃₀ L)ᶜ x
    rw [halfPlaneToDisc_discToHalfPlane, discFiniteHomeomorph.symm_apply_apply]
    exact s.property
  have hcomp := connectedComponentIn_preimage_connectedComponentIn M.halfPlaneCover
    M.halfPlaneCover_covering.continuous (⋃₀ L)ᶜ x
      (discToHalfPlane (discFiniteHomeomorph s.val)) hs
  rw [preimage_compl] at hcomp
  rw [hcomp]
  intro u hu
  obtain ⟨N, _huN, W, hW, huW, heq⟩ := M.halfPlane_geodesicCut_frontier_line_germ
    L hL hdis hgeo (discToHalfPlane (discFiniteHomeomorph s.val)) u hu
  refine ⟨N, ?_⟩
  filter_upwards [hW.mem_nhds huW] with v hv
  constructor
  · intro h
    exact ((heq ▸ ⟨h, hv⟩) : v ∈ N.carrier ∩ W).1
  · intro h
    exact ((heq.symm ▸ ⟨h, hv⟩) : v ∈ frontier _ ∩ W).1

/-- The same literal closed-lift quotient has a genuine C0 half-space atlas.
All native regularity and one-sided germs are derived from the original cut. -/
@[instance_reducible] def HyperbolicSurfaceModel.geodesicComplementCut_chartedSpace
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ChartedSpace (EuclideanHalfSpace 2) (HubbardCut M P s) := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  let N := pantsNielsenExtensionModel M P s
  have hopen := (M.geodesicComplement_open_pathConnected L hL hgeo' P hP).1
  let := N.closedRegionChartedSpace (pantsNielsenKernel M P s) (isOpen_openLiftKernel M P s hopen)
    (M.geodesicComplement_nativeKernel_regular L hL hgeo' P hP s)
    (M.geodesicComplement_nativeKernel_line_germs L hL hdis hgeo P hP s)
  exact (hubbardCutClosedKernelHomeomorph M P s).symm.chartedSpace

/-- Compact actual completed pieces have genuine finite CW type on the same
literal Hubbard cut, using its derived half-space atlas. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_finiteCWType
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) : TauCeti.FiniteCWType (HubbardCut M P s) := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let : T2Space (HubbardCut M P s) := (hubbardCutClosedKernelHomeomorph M P s).isEmbedding.t2Space
  let := M.geodesicComplementCut_chartedSpace L hL hdis hgeo P hP s
  let := M.geodesicComplementCut_compactSpace P s L hL hdis hgeo hP hcompact
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  let := hubbardCut_connectedSpace M P s hopen hconn
  exact SimplexCW.compactSurface_finiteCWType (HubbardCut M P s)

/-- The original finite geodesic-multicurve predicate supplies the genuine
half-space atlas on each of its actual completed pieces. -/
@[instance_reducible] def IsGeodesicMulticurve.hubbardCut_chartedSpace
    {C : Set (EssentialSimpleCircle X)} (hC : IsGeodesicMulticurve M C)
    (hfin : C.Finite) (P : Set X) (hP : P ∈ hubbardPieces C) (s : M.discCover ⁻¹' P) :
    ChartedSpace (EuclideanHalfSpace 2) (HubbardCut M P s) := by
  classical
  let := R.t2Space
  let L : Set (Set X) := (fun c : EssentialSimpleCircle X => range c.val) '' C
  have hL : L.Finite := hfin.image _
  have hLd : L.Pairwise Disjoint := by
    rintro Q ⟨c, hc, rfl⟩ V ⟨d, hd, rfl⟩ hne
    exact hC.1.1 hc hd (fun he => hne (congrArg (fun c : EssentialSimpleCircle X => range c.val) he))
  have hLg : ∀ Q ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = Q := by
    rintro Q ⟨c, hc, rfl⟩
    exact hC.single_traversal_witnesses c hc
  have hUnion : ⋃₀ L = hubbardCurveUnion C := by
    ext x
    simp [L, hubbardCurveUnion]
  have hK : IsClosed (hubbardCurveUnion C) :=
    (hfin.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
  have heq : hubbardPieces C = geodesicComplementComponents L := by
    unfold hubbardPieces geodesicComplementComponents
    simp only [sUnion_singleton, hUnion, hK.closure_eq]
  exact M.geodesicComplementCut_chartedSpace L hL hLd hLg P (heq ▸ hP) s

/-- The original finite geodesic multicurve has genuine finite-CW completed
pieces whenever their actual ambient closures are compact. -/
theorem IsGeodesicMulticurve.hubbardCut_finiteCWType
    {C : Set (EssentialSimpleCircle X)} (hC : IsGeodesicMulticurve M C)
    (hfin : C.Finite) (P : Set X) (hP : P ∈ hubbardPieces C) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) : TauCeti.FiniteCWType (HubbardCut M P s) := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let : T2Space (HubbardCut M P s) := (hubbardCutClosedKernelHomeomorph M P s).isEmbedding.t2Space
  let := hC.hubbardCut_chartedSpace M hfin P hP s
  let := hC.hubbardCut_compactSpace M P s hfin hP hcompact
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hP' : ∃ x ∈ (closure (hubbardCurveUnion C))ᶜ,
      connectedComponentIn (closure (hubbardCurveUnion C))ᶜ x = P := by
    simpa only [hubbardPieces, geodesicComplementComponents, sUnion_singleton, mem_ofPred_eq] using hP
  obtain ⟨x, hx, hPx⟩ := hP'
  have hopen : IsOpen P := hPx ▸ isClosed_closure.isOpen_compl.connectedComponentIn
  have hconn : IsPathConnected P := hopen.isConnected_iff_isPathConnected.mp
    (hPx ▸ isConnected_connectedComponentIn_iff.mpr hx)
  let := hubbardCut_connectedSpace M P s hopen hconn
  exact SimplexCW.compactSurface_finiteCWType (HubbardCut M P s)

end LowDimensionalTopology.Geometry.Surfaces
