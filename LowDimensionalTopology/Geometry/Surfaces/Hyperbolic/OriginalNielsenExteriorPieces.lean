module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenConstructedGeodesicRegion
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.OpenFunnelGeometry
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreRegularOpen

/-!
# The actual exterior components of the constructed original Nielsen region

Each retained original circle is the full projection of a canonical Nielsen
line in the same model. Its genuine outward open half-plane descends to an
actual Hubbard complementary component. These indexed components are
injective and exhaust exactly the complement of the same original surface.
Seeds come from proved nonemptiness, and the literal chosen covering lift is
proved equal to that same canonical open side. No exterior, funnel or
completion certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Complex.UnitDisc
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian
open LowDimensionalTopology.Geometry.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)
local notation "N" => input.stabilizerModel
local notation "P" => originalHyperbolicDiscGroup N
local notation "hNE" => input.stabilizerGeodesicRegion.non_elementary
local notation "E" => (cayleyHomeomorph.trans discFiniteHomeomorph.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The chosen genuine boundary family retains the complete native line
component, using the already proved finite-census result. -/
theorem OriginalBorderedHyperbolicInput.stabilizerBoundary_native_component
    (c : input.stabilizerBoundary) (z : ℍ) (hz : (N).halfPlaneCover z = c.val.val 1) :
    ∃ L : HalfPlaneLine, z ∈ L.carrier ∧
      connectedComponentIn (frontier input.doubleOriginalLift) z = L.carrier ∧
      (N).halfPlaneCover '' L.carrier = range c.val.val := by
  classical
  let C := input.stabilizerBoundary
  let : Fintype C := input.stabilizerGeodesicRegion.boundary_finite.fintype
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let cf : Fin (Fintype.card C) → EssentialSimpleCircle input.stabilizerSurface := fun i => (e i).val
  have hdis : Pairwise (fun i j => Disjoint (range (cf i).val) (range (cf j).val)) := by
    intro i j hij
    exact input.stabilizerGeodesicRegion.boundary_geodesic.1.1 (e i).property (e j).property
      (fun h => hij (e.injective (Subtype.ext h)))
  have hfull : (N).discCover '' frontier input.stabilizerRegion = hubbardCurveUnion C := by
    change (N).discCover '' frontier input.stabilizerGeodesicRegion.region = _
    rw [input.stabilizerGeodesicRegion.frontier_eq]
    exact (N).discCover_surjective.image_preimage _
  have hunion : hubbardCurveUnion C = ⋃ i, range (cf i).val := by
    ext y
    simp only [hubbardCurveUnion, mem_iUnion]
    constructor
    · rintro ⟨d, hd, hy⟩
      refine ⟨e.symm ⟨d, hd⟩, ?_⟩
      simpa only [cf, e.apply_symm_apply] using hy
    · rintro ⟨i, hi⟩
      exact ⟨cf i, (e i).property, hi⟩
  have hfront := hfull.trans hunion
  have hzc : (N).halfPlaneCover z = (cf (e.symm c)).val 1 := by
    simpa only [cf, e.apply_symm_apply] using hz
  simpa only [cf, e.apply_symm_apply] using
    input.stabilizerBoundaryCircle_native_component cf hdis hfront (e.symm c) z hzc

set_option backward.isDefEq.respectTransparency false in
/-- The actual constructed native frontier is the same-group Nielsen
frontier; the proved finite-area region identity is used here. -/
theorem OriginalBorderedHyperbolicInput.stabilizerRegion_frontier_eq_nielsen :
    frontier input.stabilizerRegion = frontier (fuchsianNielsenCore P hNE) := by
  change frontier input.stabilizerGeodesicRegion.region = _
  rw [input.stabilizerGeodesicRegion.eq_closedNielsenCore, frontier, closure_closure,
    fuchsianNielsenCore_interior_closure, frontier, (fuchsianNielsenCore_isOpen P hNE).interior_eq]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual retained boundary circle is exactly one canonical native
Nielsen axis projection in this same original model. -/
theorem OriginalBorderedHyperbolicInput.stabilizerBoundary_exists_canonical_line
    (c : input.stabilizerBoundary) :
    ∃ L : DiscLine, L ∈ nielsenBoundaryDiscLineFamily P hNE ∧
      (N).discCover '' ((P).finiteCoordinate.symm '' L.carrier) = range c.val.val := by
  obtain ⟨z, hz⟩ := (N).halfPlaneCover_surjective (c.val.val 1)
  obtain ⟨K, hzK, hcomp, hKproj⟩ := input.stabilizerBoundary_native_component c z hz
  have hzfront : z ∈ frontier input.doubleOriginalLift :=
    connectedComponentIn_subset _ _ (hcomp.symm ▸ hzK)
  have hEfront : E '' frontier input.doubleOriginalLift = frontier input.stabilizerRegion := by
    rw [input.stabilizerRegion_eq_cayley_image, (E).image_frontier]
  have hzD : E z ∈ frontier (fuchsianNielsenCore P hNE) := by
    rw [← input.stabilizerRegion_frontier_eq_nielsen, ← hEfront]
    exact mem_image_of_mem E hzfront
  have hzfinite : (P).finiteCoordinate (E z) ∈ (P).finiteCoordinate '' frontier (fuchsianNielsenCore P hNE) :=
    mem_image_of_mem (P).finiteCoordinate hzD
  rw [nielsenBoundaryDiscLineFamily_frontier_cover] at hzfinite
  obtain ⟨L, hzL⟩ := mem_iUnion.mp hzfinite
  obtain ⟨hL, hzL⟩ := mem_iUnion.mp hzL
  have hEL : E '' L.toHalfPlane.carrier = (P).finiteCoordinate.symm '' L.carrier := by
    rw [L.carrier_eq_cayley_image_halfPlane, image_image]
    rfl
  have hzHL : z ∈ L.toHalfPlane.carrier := by
    change discFiniteHomeomorph (discFiniteHomeomorph.symm (halfPlaneToDisc z)) ∈ L.carrier at hzL
    rw [discFiniteHomeomorph.apply_symm_apply] at hzL
    simpa only [discToHalfPlane_halfPlaneToDisc] using (L.mem_carrier _).mp hzL
  have hsub : L.toHalfPlane.carrier ⊆ frontier input.doubleOriginalLift := by
    intro w hw
    have hwD : E w ∈ frontier (fuchsianNielsenCore P hNE) := by
      have hwL : (P).finiteCoordinate (E w) ∈ L.carrier := by
        change discFiniteHomeomorph (discFiniteHomeomorph.symm (halfPlaneToDisc w)) ∈ L.carrier
        rw [discFiniteHomeomorph.apply_symm_apply]
        apply (L.mem_carrier _).mpr
        simpa only [discToHalfPlane_halfPlaneToDisc] using hw
      obtain ⟨a, ha, haw⟩ := nielsenBoundaryDiscLineFamily_subset_frontier P hNE L hL hwL
      exact (P).finiteCoordinate.injective haw ▸ ha
    rw [← input.stabilizerRegion_frontier_eq_nielsen, ← hEfront] at hwD
    exact (E).injective.mem_set_image.mp hwD
  have hLK : L.toHalfPlane.carrier = K.carrier :=
    (L.toHalfPlane.connectedComponentIn_eq_of_locally_lines input.stabilizerFrontier_native_line_germ
      hsub z hzHL).symm.trans hcomp
  refine ⟨L, hL, ?_⟩
  rw [← hEL, image_image]
  change (N).halfPlaneCover '' L.toHalfPlane.carrier = _
  rw [hLK]
  exact hKproj

set_option backward.isDefEq.respectTransparency false in
/-- A point of the genuine same-group open Nielsen core. -/
def OriginalBorderedHyperbolicInput.stabilizerNielsenPoint : (P).domain.carrier :=
  (fuchsianNielsenCore_isConnected P hNE).nonempty.choose

set_option backward.isDefEq.respectTransparency false in
theorem OriginalBorderedHyperbolicInput.stabilizerNielsenPoint_mem :
    input.stabilizerNielsenPoint ∈ fuchsianNielsenCore P hNE :=
  (fuchsianNielsenCore_isConnected P hNE).nonempty.choose_spec

set_option backward.isDefEq.respectTransparency false in
/-- The canonical line is chosen from the proved full-circle projection. -/
def OriginalBorderedHyperbolicInput.stabilizerExteriorLine (c : input.stabilizerBoundary) : DiscLine :=
  (input.stabilizerBoundary_exists_canonical_line c).choose

set_option backward.isDefEq.respectTransparency false in
theorem OriginalBorderedHyperbolicInput.stabilizerExteriorLine_mem (c : input.stabilizerBoundary) :
    input.stabilizerExteriorLine c ∈ nielsenBoundaryDiscLineFamily P hNE :=
  (input.stabilizerBoundary_exists_canonical_line c).choose_spec.1

set_option backward.isDefEq.respectTransparency false in
theorem OriginalBorderedHyperbolicInput.stabilizerExteriorLine_projection (c : input.stabilizerBoundary) :
    (N).discCover '' ((P).finiteCoordinate.symm '' (input.stabilizerExteriorLine c).carrier) = range c.val.val :=
  (input.stabilizerBoundary_exists_canonical_line c).choose_spec.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual outward open side corresponding to this same retained circle. -/
def OriginalBorderedHyperbolicInput.stabilizerExterior (c : input.stabilizerBoundary) :
    Set input.stabilizerSurface :=
  (N).homeomorph ⁻¹' projectedNielsenFunnelInterior P (input.stabilizerExteriorLine c) input.stabilizerNielsenPoint

set_option backward.isDefEq.respectTransparency false in
/-- The quotient frontier used for every exterior is exactly the original
retained circle union on the same surface. -/
theorem OriginalBorderedHyperbolicInput.stabilizerBoundary_homeomorph_image :
    (N).homeomorph '' hubbardCurveUnion input.stabilizerBoundary =
      mobiusDomainProjection (P).domain '' frontier (fuchsianNielsenCore P hNE) := by
  have hfull : (N).discCover '' frontier input.stabilizerRegion =
      hubbardCurveUnion input.stabilizerBoundary := by
    change (N).discCover '' frontier input.stabilizerGeodesicRegion.region = _
    rw [input.stabilizerGeodesicRegion.frontier_eq]
    exact (N).discCover_surjective.image_preimage _
  rw [← hfull, image_image, input.stabilizerRegion_frontier_eq_nielsen]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Every outward side is a true component of the whole original boundary
complement. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExterior_component
    (c : input.stabilizerBoundary) (x : input.stabilizerSurface) (hx : x ∈ input.stabilizerExterior c) :
    connectedComponentIn (hubbardCurveUnion input.stabilizerBoundary)ᶜ x = input.stabilizerExterior c := by
  have hpcomp := projectedNielsenFunnelInterior_component P hNE (input.stabilizerExteriorLine c)
    (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem
    ((N).homeomorph x) hx
  have hxB : x ∈ (hubbardCurveUnion input.stabilizerBoundary)ᶜ := by
    intro hxB
    have hmem : (N).homeomorph x ∈ mobiusDomainProjection (P).domain ''
        frontier (fuchsianNielsenCore P hNE) :=
      input.stabilizerBoundary_homeomorph_image ▸ mem_image_of_mem (N).homeomorph hxB
    have hcompmem : (N).homeomorph x ∈ connectedComponentIn
        (mobiusDomainProjection (P).domain '' frontier (fuchsianNielsenCore P hNE))ᶜ ((N).homeomorph x) :=
      hpcomp.symm ▸ hx
    exact connectedComponentIn_subset _ _ hcompmem hmem
  apply (N).homeomorph.injective.image_injective
  rw [(N).homeomorph.image_connectedComponentIn hxB, (N).homeomorph.image_compl,
    input.stabilizerBoundary_homeomorph_image, hpcomp]
  exact ((N).homeomorph.surjective.image_preimage _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The true open side has points; no exterior seed is postulated. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExterior_nonempty (c : input.stabilizerBoundary) :
    (input.stabilizerExterior c).Nonempty := by
  obtain ⟨x, hx⟩ := (projectedNielsenFunnelInterior_geometry P hNE (input.stabilizerExteriorLine c)
    (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem).2.nonempty
  exact ⟨(N).homeomorph.symm x, (N).homeomorph.apply_symm_apply x ▸ hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- The finite actual circle union is closed, without compactness of the whole surface. -/
theorem OriginalBorderedHyperbolicInput.stabilizerBoundary_union_closed :
    IsClosed (hubbardCurveUnion input.stabilizerBoundary) := by
  let := input.stabilizerRiemannSurface.t2Space
  let : Fintype input.stabilizerBoundary := input.stabilizerGeodesicRegion.boundary_finite.fintype
  have he : hubbardCurveUnion input.stabilizerBoundary = ⋃ c : input.stabilizerBoundary, range c.val.val := by
    ext x
    simp only [hubbardCurveUnion, mem_iUnion]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨⟨c, hc⟩, hx⟩, fun ⟨c, hx⟩ => ⟨c.val, c.property, hx⟩⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun c => (isCompact_range c.val.val.continuous).isClosed)

set_option backward.isDefEq.respectTransparency false in
/-- The actual outward side belongs to the unchanged Hubbard piece index. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExterior_mem_hubbardPieces (c : input.stabilizerBoundary) :
    input.stabilizerExterior c ∈ hubbardPieces input.stabilizerBoundary := by
  obtain ⟨x, hx⟩ := input.stabilizerExterior_nonempty c
  have hcomp := input.stabilizerExterior_component c x hx
  have hxB : x ∈ (hubbardCurveUnion input.stabilizerBoundary)ᶜ :=
    connectedComponentIn_subset _ _ (hcomp.symm ▸ hx)
  change ∃ y ∈ (⋃₀ ({closure (hubbardCurveUnion input.stabilizerBoundary)} :
    Set (Set input.stabilizerSurface)))ᶜ, connectedComponentIn
      (⋃₀ ({closure (hubbardCurveUnion input.stabilizerBoundary)} :
        Set (Set input.stabilizerSurface)))ᶜ y = _
  simpa only [sUnion_singleton, input.stabilizerBoundary_union_closed.closure_eq] using ⟨x, hxB, hcomp⟩

set_option backward.isDefEq.respectTransparency false in
/-- This actual complementary component, with its original Hubbard index. -/
def OriginalBorderedHyperbolicInput.stabilizerExteriorIndex (c : input.stabilizerBoundary) :
    HubbardPieceIndex input.stabilizerBoundary :=
  ⟨input.stabilizerExterior c, input.stabilizerExterior_mem_hubbardPieces c⟩

set_option backward.isDefEq.respectTransparency false in
/-- The chosen circle retains exactly the same whole-quotient axis. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExteriorLine_quotient_projection
    (c : input.stabilizerBoundary) :
    mobiusDomainProjection (P).domain '' ((P).finiteCoordinate.symm ''
      (input.stabilizerExteriorLine c).carrier) = (N).homeomorph '' range c.val.val := by
  rw [← input.stabilizerExteriorLine_projection c,
    Set.image_image (N).homeomorph (N).discCover]
  have hf : (fun z => (N).homeomorph ((N).discCover z)) = mobiusDomainProjection (P).domain := by
    funext z
    exact (N).homeomorph.apply_symm_apply _
  rw [hf]

set_option backward.isDefEq.respectTransparency false in
/-- Distinct original boundary circles determine distinct actual outward
components. This uses the full-axis projection, not only a local side choice. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExterior_injective :
    Function.Injective input.stabilizerExterior := by
  intro c d he
  by_contra hcd
  obtain ⟨x, hx⟩ := input.stabilizerExterior_nonempty c
  have hd : x ∈ input.stabilizerExterior d := he ▸ hx
  have haxes := nielsenOriginalClosedFunnel_axis_projection_eq_of_funnel_inter P hNE
    (input.stabilizerExteriorLine c) (input.stabilizerExteriorLine d)
    (input.stabilizerExteriorLine_mem c) (input.stabilizerExteriorLine_mem d)
    input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem ((N).homeomorph x) hx.1 hd.1
  rw [input.stabilizerExteriorLine_quotient_projection c,
    input.stabilizerExteriorLine_quotient_projection d] at haxes
  have htrace := (N).homeomorph.injective.image_injective haxes
  have hne : c.val ≠ d.val := fun h => hcd (Subtype.ext h)
  have hdis := input.stabilizerGeodesicRegion.boundary_geodesic.1.1 c.property d.property hne
  have hc1 : c.val.val 1 ∈ range c.val.val := mem_range_self 1
  have hd1 : c.val.val 1 ∈ range d.val.val := htrace ▸ hc1
  exact disjoint_left.mp hdis hc1 hd1

set_option backward.isDefEq.respectTransparency false in
/-- The actual indexed exterior map is injective in the unchanged Hubbard index. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExteriorIndex_injective :
    Function.Injective input.stabilizerExteriorIndex := by
  intro c d he
  exact input.stabilizerExterior_injective (congrArg Subtype.val he)

set_option backward.isDefEq.respectTransparency false in
/-- Its actual original region image is the same whole-group closed core. -/
theorem OriginalBorderedHyperbolicInput.stabilizerRegion_image_eq_core :
    (N).discCover '' input.stabilizerRegion = originalModelConvexCore N hNE := by
  have he : (N).homeomorph '' ((N).discCover '' input.stabilizerRegion) = threeBoundaryClosedCore P hNE := by
    rw [image_image]
    change _ = mobiusDomainProjection (P).domain '' closure (fuchsianNielsenCore P hNE)
    rw [← input.stabilizerGeodesicRegion.eq_closedNielsenCore]
    congr 1
  change _ = (N).homeomorph ⁻¹' threeBoundaryClosedCore P hNE
  rw [← he]
  exact ((N).homeomorph.injective.preimage_image _).symm

set_option backward.isDefEq.respectTransparency false in
/-- All actual exterior components together exhaust exactly the complement
of the same original bordered surface. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExterior_union :
    (⋃ c : input.stabilizerBoundary, input.stabilizerExterior c) =
      ((N).discCover '' input.stabilizerRegion)ᶜ := by
  classical
  have hcore := originalModelConvexCore_eq_compl_funnelInteriors N hNE
    input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem
  rw [← input.stabilizerRegion_image_eq_core] at hcore
  have hfull : ((N).discCover '' input.stabilizerRegion)ᶜ =
      ⋃ L : nielsenBoundaryDiscLineFamily P hNE,
        (N).homeomorph ⁻¹' projectedNielsenFunnelInterior P L.val input.stabilizerNielsenPoint := by
    rw [hcore, compl_compl]
  rw [hfull]
  apply subset_antisymm
  · intro x hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨input.stabilizerExteriorLine c, input.stabilizerExteriorLine_mem c⟩, hc⟩
  · intro x hx
    obtain ⟨L, hxL⟩ := mem_iUnion.mp hx
    obtain ⟨γ, _hγ, hγrange⟩ := L.val.toHalfPlane.exists_isometric_param
    let a : (P).domain.carrier := (P).finiteCoordinate.symm (halfPlaneToDisc (γ 0))
    have haL : a ∈ (P).finiteCoordinate.symm '' L.val.carrier := by
      refine ⟨halfPlaneToDisc (γ 0), ?_, rfl⟩
      apply (L.val.mem_carrier _).mpr
      simpa only [discToHalfPlane_halfPlaneToDisc] using (hγrange ▸ mem_range_self 0)
    have hafront : a ∈ frontier (fuchsianNielsenCore P hNE) := by
      obtain ⟨b, hb, hba⟩ := nielsenBoundaryDiscLineFamily_subset_frontier P hNE L.val L.property
        (show (P).finiteCoordinate a ∈ L.val.carrier by
          dsimp only [a]
          rw [(P).finiteCoordinate.apply_symm_apply]
          exact (L.val.mem_carrier _).mpr (by
            simpa only [discToHalfPlane_halfPlaneToDisc] using (hγrange ▸ mem_range_self 0)))
      exact (P).finiteCoordinate.injective hba ▸ hb
    have haB : (N).discCover a ∈ hubbardCurveUnion input.stabilizerBoundary := by
      have haR : a ∈ frontier input.stabilizerRegion :=
        input.stabilizerRegion_frontier_eq_nielsen.symm ▸ hafront
      have hf : frontier input.stabilizerRegion = (N).discCover ⁻¹'
          hubbardCurveUnion input.stabilizerBoundary := input.stabilizerGeodesicRegion.frontier_eq
      have hm : a ∈ (N).discCover ⁻¹' hubbardCurveUnion input.stabilizerBoundary := hf ▸ haR
      exact hm
    obtain ⟨c, hc⟩ := mem_iUnion.mp haB
    obtain ⟨hc, hac⟩ := mem_iUnion.mp hc
    let d : input.stabilizerBoundary := ⟨c, hc⟩
    have haπ : mobiusDomainProjection (P).domain a ∈ mobiusDomainProjection (P).domain ''
        ((P).finiteCoordinate.symm '' (input.stabilizerExteriorLine d).carrier) := by
      rw [input.stabilizerExteriorLine_quotient_projection d]
      exact ⟨(N).discCover a, hac, (N).homeomorph.apply_symm_apply _⟩
    have hclosed := nielsenOriginalClosedFunnel_projection_eq_of_axis_inter P hNE L.val
      (input.stabilizerExteriorLine d) L.property (input.stabilizerExteriorLine_mem d)
      input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem
      (mobiusDomainProjection (P).domain a) ⟨a, haL, rfl⟩ haπ
    have haxis : mobiusDomainProjection (P).domain '' ((P).finiteCoordinate.symm '' L.val.carrier) =
        mobiusDomainProjection (P).domain '' ((P).finiteCoordinate.symm ''
          (input.stabilizerExteriorLine d).carrier) := by
      rw [← nielsenOriginalClosedFunnel_projection_inter_core P hNE L.val L.property
        input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem,
        ← nielsenOriginalClosedFunnel_projection_inter_core P hNE (input.stabilizerExteriorLine d)
          (input.stabilizerExteriorLine_mem d) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem,
        hclosed]
    have hopen : projectedNielsenFunnelInterior P L.val input.stabilizerNielsenPoint =
        projectedNielsenFunnelInterior P (input.stabilizerExteriorLine d) input.stabilizerNielsenPoint := by
      change (_ \ _) = (_ \ _)
      rw [haxis]
      exact congrArg (fun T => T \ _) hclosed
    have hxd : (N).homeomorph x ∈ projectedNielsenFunnelInterior P
        (input.stabilizerExteriorLine d) input.stabilizerNielsenPoint := hopen ▸ hxL
    exact mem_iUnion.mpr ⟨d, hxd⟩

set_option backward.isDefEq.respectTransparency false in
/-- A genuine point on the actual native open side supplies every exterior
seed, in the same covering space. -/
def OriginalBorderedHyperbolicInput.stabilizerExteriorSeed (c : input.stabilizerBoundary) :
    (N).discCover ⁻¹' (input.stabilizerExteriorIndex c).val := by
  let hg := nielsenOriginalOpenFunnel_geometry P hNE (input.stabilizerExteriorLine c)
    (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem
  let z := hg.1.choose
  refine ⟨z, ?_⟩
  change (N).homeomorph ((N).discCover z) ∈ projectedNielsenFunnelInterior P
    (input.stabilizerExteriorLine c) input.stabilizerNielsenPoint
  rw [show (N).homeomorph ((N).discCover z) = mobiusDomainProjection (P).domain z from
    (N).homeomorph.apply_symm_apply _]
  exact nielsenOriginalOpenFunnel_projection P hNE (input.stabilizerExteriorLine c)
    (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem ▸
      mem_image_of_mem (mobiusDomainProjection (P).domain) hg.1.choose_spec

set_option backward.isDefEq.respectTransparency false in
/-- The literal chosen lift for the actual exterior index is precisely the
original canonical open funnel, not a replacement component. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExterior_chosen_component (c : input.stabilizerBoundary) :
    connectedComponentIn ((N).discCover ⁻¹' (input.stabilizerExteriorIndex c).val)
      (input.stabilizerExteriorSeed c).val =
      nielsenOriginalOpenFunnel P (input.stabilizerExteriorLine c) input.stabilizerNielsenPoint := by
  have hpre : (N).discCover ⁻¹' (input.stabilizerExteriorIndex c).val =
      mobiusDomainProjection (P).domain ⁻¹' projectedNielsenFunnelInterior P
        (input.stabilizerExteriorLine c) input.stabilizerNielsenPoint := by
    ext z
    change (N).homeomorph ((N).discCover z) ∈ projectedNielsenFunnelInterior P
      (input.stabilizerExteriorLine c) input.stabilizerNielsenPoint ↔
        mobiusDomainProjection (P).domain z ∈ projectedNielsenFunnelInterior P
          (input.stabilizerExteriorLine c) input.stabilizerNielsenPoint
    rw [show (N).homeomorph ((N).discCover z) = mobiusDomainProjection (P).domain z from
      (N).homeomorph.apply_symm_apply _]
  apply (congrArg (fun T : Set extendedUnitDisc =>
    connectedComponentIn T (input.stabilizerExteriorSeed c).val) hpre).trans
  exact nielsenOriginalOpenFunnel_covering_component P hNE (input.stabilizerExteriorLine c)
    (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem
    (input.stabilizerExteriorSeed c).val
    (nielsenOriginalOpenFunnel_geometry P hNE (input.stabilizerExteriorLine c)
      (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem).1.choose_spec

set_option backward.isDefEq.respectTransparency false in
/-- The actual exterior index is open in the original whole surface. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExteriorIndex_isOpen (c : input.stabilizerBoundary) :
    IsOpen (input.stabilizerExteriorIndex c).val :=
  ((projectedNielsenFunnelInterior_geometry P hNE (input.stabilizerExteriorLine c)
    (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem).1).preimage
      (N).homeomorph.continuous

set_option backward.isDefEq.respectTransparency false in
/-- Its actual connected open side is path connected in the inherited
Riemann-surface topology. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExteriorIndex_isPathConnected (c : input.stabilizerBoundary) :
    IsPathConnected (input.stabilizerExteriorIndex c).val := by
  let := input.stabilizerRiemannSurface.toRiemannAtlas.toChartedSpace
  let := input.stabilizerRiemannSurface.toRiemannAtlas.isManifold
  apply (input.stabilizerExteriorIndex_isOpen c).isConnected_iff_isPathConnected.mp
  have hg := (projectedNielsenFunnelInterior_geometry P hNE (input.stabilizerExteriorLine c)
    (input.stabilizerExteriorLine_mem c) input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem).2
  have he : (input.stabilizerExteriorIndex c).val = (N).homeomorph.symm ''
      projectedNielsenFunnelInterior P (input.stabilizerExteriorLine c) input.stabilizerNielsenPoint := by
    exact (congrFun (N).homeomorph.image_symm _).symm
  rw [he]
  exact hg.image _ (N).homeomorph.symm.continuous.continuousOn

end LowDimensionalTopology.Geometry.Surfaces
