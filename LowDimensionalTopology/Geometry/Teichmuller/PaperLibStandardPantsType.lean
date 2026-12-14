/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsSignature
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsOriginalComponents
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreClassification
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutGeodesicFrontier
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutCompletion

/-! Every actual standard component has the literal planar pants type.
The genuine original signature produces its same-group core homeomorphism,
which the real quotient square transports to every ambient standard
component and every straightened original component. No reference FN
realization or pants-recognition hypothesis is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.PantsDecomposition

variable {g : ℕ} (hg : 2 ≤ g)
local notation "P" => standardPantsDecomposition hg

/-- The unchanged actual kernel is an original hyperbolic pair of pants. -/
theorem paperLibPantsOriginalKernel_isHyperbolicPairOfPants
    (p : Fin (2 * g - 3 + 1)) :
    IsHyperbolicPairOfPants (paperLibPantsQuotientModel hg p) (paperLibPantsOriginalKernel hg p) := by
  refine ⟨paperLibPantsOriginalKernel_isOpen hg p,
    paperLibPantsOriginalKernel_compact_closure hg p, ?_, ?_⟩
  · rw [paperLibPantsOriginalKernel_eq_openCore]
    exact threeBoundaryOpenCore_homeomorphic_pantsPlanarRegion (paperLibPants_originalNielsenSignature hg p)
  · intro x hx
    have hm : connectedComponentIn (frontier (paperLibPantsOriginalKernel hg p)) x ∈
        range (fun s : Fin 3 => range (paperLibPantsOriginalCuff hg p s).curve) := by
      rw [paperLibPantsOriginalCuff_frontier_census]
      exact ⟨x, hx, rfl⟩
    obtain ⟨s, hs⟩ := hm
    exact ⟨paperLibPantsOriginalCuff hg p s, paperLibPantsOriginalCuff_simple hg p s, hs⟩

/-- Each literal projected standard pants-tile component is homeomorphic
to the original radius-two planar pants region. -/
theorem paperLibStandardPantsComponent_homeomorphic_pantsPlanarRegion
    (p : Fin (2 * g - 3 + 1)) :
    Nonempty (paperLibStandardPantsComponent hg p ≃ₜ pantsPlanarRegion) := by
  obtain ⟨e⟩ := (paperLibPantsOriginalKernel_isHyperbolicPairOfPants hg p).2.2.1
  let F := paperLibPantsQuotientHomeomorph hg p
  let hK : (P).pantsOrbitKernel p ≃ₜ paperLibPantsOriginalKernel hg p :=
    (F.image _).trans (Homeomorph.setCongr (paperLibPantsQuotientHomeomorph_kernel_image hg p))
  exact ⟨(paperLibStandardPantsIntrinsicComponentHomeomorph hg p).symm.trans (hK.trans e)⟩

/-- Every component of the literal standard cuff complement, with none
selected or omitted, has the original planar pants type. -/
theorem paperLibStandardPantsComplementComponents_homeomorphic_pantsPlanarRegion
    (C : Set (HyperbolicSurface hg))
    (hC : C ∈ geodesicComplementComponents
      (range (fun j => range (paperLibStandardPantsCircle hg j).val))) :
    Nonempty (C ≃ₜ pantsPlanarRegion) := by
  obtain ⟨x, hx, hCx⟩ := hC
  have hxV : x ∈ (paperLibStandardPantsCut hg)ᶜ := by
    simpa only [sUnion_range, paperLibStandardPantsCut] using hx
  rw [← iUnion_paperLibStandardPantsComponent hg] at hxV
  obtain ⟨p, hp⟩ := mem_iUnion.mp hxV
  have he : C = paperLibStandardPantsComponent hg p := by
    have hh : connectedComponentIn (paperLibStandardPantsCut hg)ᶜ x = C := by
      simpa only [sUnion_range, paperLibStandardPantsCut] using hCx
    exact hh.symm.trans (paperLibStandardPantsComponent_connectedComponentIn hg p hp)
  rw [he]
  exact paperLibStandardPantsComponent_homeomorphic_pantsPlanarRegion hg p

/-- On the original closed surface, an actual straightened standard
component satisfies every clause of the original hyperbolic pants predicate. -/
theorem paperLibOriginalStandardComponent_isHyperbolicPairOfPants
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (hfamily : IsSimpleGeodesicFamily M (range (fun j => range (q j).curve)))
    (f : HyperbolicSurface hg ≃ₜ X)
    (C : Set X) (hC : C ∈ geodesicComplementComponents (range (fun j => range (q j).curve)))
    (C₀ : Set (HyperbolicSurface hg))
    (hC₀ : C₀ ∈ geodesicComplementComponents
      (range (fun j => range (paperLibStandardPantsCircle hg j).val)))
    (himage : C = f '' C₀) : IsHyperbolicPairOfPants M C := by
  let := R.t2Space
  let := R.compactSpace
  have hfin : (range (fun j => range (q j).curve)).Finite := finite_range _
  have hgeo : ∀ T ∈ range (fun j => range (q j).curve),
      ∃ r : OriginalClosedGeodesic M, range r.curve = T := by
    intro T hT
    obtain ⟨r, _hr, htrace⟩ := hfamily.1 T hT
    exact ⟨r, htrace⟩
  have hopen := (M.geodesicComplement_open_pathConnected _ hfin hgeo C hC).1
  refine ⟨hopen, isClosed_closure.isCompact, ?_,
    M.geodesicComplement_geodesicFrontier _ hfin hfamily.2 hfamily.1 C hC⟩
  obtain ⟨e⟩ := paperLibStandardPantsComplementComponents_homeomorphic_pantsPlanarRegion hg C₀ hC₀
  exact ⟨(Homeomorph.setCongr himage).trans ((f.image C₀).symm.trans e)⟩

/-- Without a pre-existing reference realization, the actual standard
`3g - 3` geodesic cuffs have exactly `2g - 2` actual complementary pieces,
and ALL those pieces are original hyperbolic pairs of pants. -/
theorem exists_original_standard_pants_decomposition_geometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (hgenus : R.HasGenus g) (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ (q : Fin (3 * g - 3) → OriginalClosedGeodesic M)
      (f : HyperbolicSurface hg ≃ₜ X)
      (component : Fin (2 * g - 2) ≃
        {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (q j).curve))}),
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsSimpleGeodesicFamily M (range (fun j => range (q j).curve)) ∧
      (∀ j, f '' range (paperLibStandardPantsCircle hg j).val = range (q j).curve) ∧
      (∀ a, (component a).val = f '' (paperLibStandardPantsComponentEquiv hg a).val) ∧
      (∀ C ∈ geodesicComplementComponents (range (fun j => range (q j).curve)),
        IsHyperbolicPairOfPants M C) ∧
      (geodesicComplementComponents (range (fun j => range (q j).curve))).ncard = 2 * g - 2 := by
  obtain ⟨q, f, component, hsimple, hdistinct, hfamily, himage, hcomponent, hcount, _hfree⟩ :=
    exists_original_standard_pants_cuff_component_straightening hg hgenus M
  refine ⟨q, f, component, hsimple, hdistinct, hfamily, himage, hcomponent, ?_, hcount⟩
  intro C hC
  obtain ⟨a, ha⟩ := component.surjective ⟨C, hC⟩
  have he : C = f '' (paperLibStandardPantsComponentEquiv hg a).val :=
    (congrArg Subtype.val ha).symm.trans (hcomponent a)
  exact paperLibOriginalStandardComponent_isHyperbolicPairOfPants hg M q hfamily f C hC
    (paperLibStandardPantsComponentEquiv hg a).val (paperLibStandardPantsComponentEquiv hg a).property he

end LowDimensionalTopology.Geometry.Teichmuller
