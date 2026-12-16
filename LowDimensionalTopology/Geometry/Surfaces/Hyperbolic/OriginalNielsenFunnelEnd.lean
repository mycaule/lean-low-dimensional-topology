module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenIntrinsicFunnel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCircleImage
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsWholeModelEquivalence
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreGeodesicBoundary

/-!
# Actual original funnel ends and the whole Nielsen core

For a given original whole model and matching original point metric, a
canonical boundary line produces the entire unchanged OriginalHasFunnelEnd
contract. The simple circle, its geodesic clock, the single-circle complement
component, genuine uniform intrinsic completion, closed projection and full
standard half-annulus are all constructed. No funnel or completion data are
supplied as assumptions. The original no-funnel condition therefore forces
this actual same-group Nielsen core to fill the whole disc. The given model,
point-metric match, finite generation and non-elementarity remain explicit;
this does not assert whole-model availability for an arbitrary bordered G.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology UniformSpace
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian
open LowDimensionalTopology.Geometry.Teichmuller

set_option backward.isDefEq.respectTransparency false in
/-- Any actual canonical boundary of a finitely generated whole model gives
a genuine funnel end in the unchanged matching original metric. All circle,
component, intrinsic completion and standard-funnel data are constructed. -/
theorem originalHasFunnelEnd_of_nielsenBoundaryLine
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, (letI := G.metric; dist x y) = M.distance x y)
    (hNE : DiscreteGroups.IsNonElementary M.group) (hFG : M.group.FG)
    (L : DiscLine) (hL : L ∈ nielsenBoundaryDiscLineFamily (originalHyperbolicDiscGroup M) hNE) :
    OriginalHasFunnelEnd G := by
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  let D := originalHyperbolicDiscGroup M
  let N := threeBoundaryQuotientModel D M.no_elliptic
  obtain ⟨q₀, hq₀, htrace₀⟩ := nielsenBoundaryLine_original_simple_closed_geodesic D M.no_elliptic hNE hFG L hL
  obtain ⟨q, hq, _hqpoint, hqtrace, _hqlength⟩ :=
    q₀.exists_simple_homeomorphic_image hq₀ M M.homeomorph.symm (fun _ => rfl)
  have hqaxis : range q.curve = M.discCover '' (D.finiteCoordinate.symm '' L.carrier) := by
    rw [hqtrace, htrace₀]
    change M.homeomorph.symm '' (mobiusDomainProjection D.domain '' _) =
      (M.homeomorph.symm ∘ mobiusDomainProjection D.domain) '' _
    rw [image_comp]
  obtain ⟨c, hcinj, hcrange, _hclock⟩ := q.exists_constantSpeed_circle hq
  have hctrace : range c = M.discCover '' (D.finiteCoordinate.symm '' L.carrier) := hcrange.trans hqaxis
  have hcclosed : IsClosedEmbedding c := c.continuous.isClosedEmbedding hcinj
  have hcgeo : OriginalGeodesicCircleImage G c :=
    originalGeodesicCircleImage_of_simple_originalGeodesic M G hmetric q hq c hcrange
  let w : D.domain.carrier := (fuchsianNielsenCore_isConnected D hNE).nonempty.choose
  have hw : w ∈ fuchsianNielsenCore D hNE := (fuchsianNielsenCore_isConnected D hNE).nonempty.choose_spec
  let P : Set X := M.homeomorph ⁻¹' projectedNielsenFunnelInterior D L w
  have hprojgeo := projectedNielsenFunnelInterior_geometry D hNE L hL w hw
  have hP : IsOpen P := hprojgeo.1.preimage M.homeomorph.continuous
  have hPc : IsConnected P := by
    have he : P = M.homeomorph.symm '' projectedNielsenFunnelInterior D L w :=
      (congrFun M.homeomorph.image_symm _).symm
    rw [he]
    exact hprojgeo.2.image _ M.homeomorph.symm.continuous.continuousOn
  have hconn : IsPathConnected P := hP.isConnected_iff_isPathConnected.mp hPc
  obtain ⟨z₀, hz₀⟩ := (nielsenOriginalOpenFunnel_geometry D hNE L hL w hw).1
  let z : extendedUnitDisc := z₀
  have hz : z ∈ nielsenOriginalOpenFunnel D L w := hz₀
  have hzP : M.discCover z ∈ P := by
    change M.homeomorph (M.discCover z) ∈ projectedNielsenFunnelInterior D L w
    rw [show M.homeomorph (M.discCover z) = mobiusDomainProjection D.domain z from M.homeomorph.apply_symm_apply _]
    exact nielsenOriginalOpenFunnel_projection D hNE L hL w hw ▸
      mem_image_of_mem (mobiusDomainProjection D.domain) hz
  let s : M.discCover ⁻¹' P := ⟨z, hzP⟩
  have hpre : M.discCover ⁻¹' P = mobiusDomainProjection D.domain ⁻¹' projectedNielsenFunnelInterior D L w := by
    ext a
    change M.homeomorph (M.discCover a) ∈ projectedNielsenFunnelInterior D L w ↔ _
    rw [show M.homeomorph (M.discCover a) = mobiusDomainProjection D.domain a from M.homeomorph.apply_symm_apply _]
    rfl
  have hchosen : connectedComponentIn (M.discCover ⁻¹' P) s.val = nielsenOriginalOpenFunnel D L w :=
    (congrArg (fun T : Set extendedUnitDisc => connectedComponentIn T z) hpre).trans
      (nielsenOriginalOpenFunnel_covering_component D hNE L hL w hw z hz)
  have hfullimage (T : Set extendedUnitDisc) :
      M.homeomorph '' (M.discCover '' T) = mobiusDomainProjection D.domain '' T := by
    rw [image_image]
    congr 1
    funext a
    exact M.homeomorph.apply_symm_apply _
  have hPimage : M.homeomorph '' P = projectedNielsenFunnelInterior D L w :=
    M.homeomorph.surjective.image_preimage _
  have hdiff : P = (M.discCover '' nielsenOriginalClosedFunnel D L w) \ range c := by
    apply M.homeomorph.injective.image_injective
    rw [hPimage, image_sdiff M.homeomorph.injective, hctrace, hfullimage, hfullimage]
    rfl
  have hPA : P ⊆ (range c)ᶜ := by
    rw [hdiff]
    exact sdiff_subset_compl _ _
  have hrelative : IsClopen ((Subtype.val : ((range c)ᶜ : Set X) → X) ⁻¹' P) := by
    refine ⟨?_, hP.preimage continuous_subtype_val⟩
    have he : (Subtype.val : ((range c)ᶜ : Set X) → X) ⁻¹' P =
        Subtype.val ⁻¹' (M.discCover '' nielsenOriginalClosedFunnel D L w) := by
      ext y
      rw [hdiff]
      exact ⟨fun h => h.1, fun h => ⟨h, y.property⟩⟩
    rw [he]
    have hc : IsClosed (M.discCover '' nielsenOriginalClosedFunnel D L w) := by
      have hh := originalNielsenFunnel_projectedClosedLift_isClosed M hNE L hL w hw P s hchosen
      rw [hubbardClosedLift, hchosen, (nielsenOriginalOpenFunnel_geometry D hNE L hL w hw).2.2.2.1] at hh
      exact hh
    exact hc.preimage continuous_subtype_val
  have hcomponent : connectedComponentIn (range c)ᶜ (M.discCover z) = P := by
    apply subset_antisymm
    · rw [connectedComponentIn_eq_image (hPA hzP)]
      rintro y ⟨v, hv, rfl⟩
      exact hrelative.connectedComponent_subset
        (show (⟨M.discCover z, hPA hzP⟩ : ((range c)ᶜ : Set X)).val ∈ P from hzP) hv
    · exact hPc.isPreconnected.subset_connectedComponentIn hzP hPA
  have hdata := originalNielsenFunnel_exists_intrinsic_halfAnnulus M hNE L hL w hw P s hchosen G hmetric hFG hP hconn
  have htwo : (2 : ℕ) ≠ 0 := by decide
  let T : Set X → Prop := fun Q =>
    ∃ W : OriginalIntrinsicCutCompletion G Q, IsClosedEmbedding W.project ∧
      ∃ ρ : ℝ, ∃ hρ : 1 < ρ,
        ∃ Mρ : HyperbolicSurfaceModel (roundAnnulusSurface (ρ ^ 2) (one_lt_pow₀ hρ htwo)),
        ∃ e : W.Completed ≃ₜ hubbardHalfAnnulus ρ,
          (letI := W.completedMetric
           ∀ a b : W.Completed, edist a b =
             hubbardPieceLengthInf Mρ (hubbardHalfAnnulus ρ) (e a) (e b)) ∧
          e '' range W.inclusion = {v | ρ < ‖v.val.val‖} ∧
          W.project '' (range W.inclusion)ᶜ = range c
  have hTP : T P := by
    dsimp only [T]
    rw [hctrace]
    exact hdata
  have hTC : T (connectedComponentIn (range c)ᶜ (M.discCover z)) := hcomponent.symm ▸ hTP
  exact ⟨c, hcclosed, hcgeo, M.discCover z, hPA hzP, hTC⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original no-funnel condition forces the actual Nielsen core to fill
the whole given model, rather than merely excluding a chosen list of ends. -/
theorem nielsenCore_eq_univ_of_originalHasNoFunnelEnds
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, (letI := G.metric; dist x y) = M.distance x y)
    (hNE : DiscreteGroups.IsNonElementary M.group) (hFG : M.group.FG)
    (hno : OriginalHasNoFunnelEnds G) :
    fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE = univ := by
  let D := originalHyperbolicDiscGroup M
  let := discRiemannSurface.connectedSpace
  have hlines : nielsenBoundaryDiscLineFamily D hNE = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro L hL
    exact hno (originalHasFunnelEnd_of_nielsenBoundaryLine M G hmetric hNE hFG L hL)
  have hfrimage : D.finiteCoordinate '' frontier (fuchsianNielsenCore D hNE) = ∅ := by
    rw [nielsenBoundaryDiscLineFamily_frontier_cover]
    simp only [hlines, mem_empty_iff_false, iUnion_of_empty, iUnion_empty]
  have hfr : frontier (fuchsianNielsenCore D hNE) = ∅ := image_eq_empty.mp hfrimage
  have hc : IsClopen (fuchsianNielsenCore D hNE) := isClopen_iff_frontier_eq_empty.mpr hfr
  exact IsClopen.eq_univ hc (fuchsianNielsenCore_isConnected D hNE).nonempty

end LowDimensionalTopology.Geometry.Surfaces
