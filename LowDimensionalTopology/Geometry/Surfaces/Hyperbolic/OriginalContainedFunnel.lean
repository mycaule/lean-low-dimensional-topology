module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalEmbeddedIntrinsicCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalEmbeddedGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenFunnelEnd

/-!
# A whole ambient funnel retained by the original surface is an original end

The actual closed isometric inclusion identifies every point of a canonical
funnel with an original point. Its original circle, true complement component,
uniform intrinsic completion and standard half-annulus are pulled back to
the unchanged original surface. An outward funnel absent from the original
image does not satisfy the containment premise.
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
/-- An entire canonical closed funnel contained in the original image
produces the unchanged original funnel-end contract on the same S. -/
theorem originalHasFunnelEnd_of_contained_nielsenFunnel
    {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    {R : RiemannSurface Y} (M : HyperbolicSurfaceModel R)
    (j : S → Y) (hj : IsClosedEmbedding j)
    (hmetric : ∀ x y : S, G.metric.dist x y = M.distance (j x) (j y))
    (hNE : DiscreteGroups.IsNonElementary M.group) (hFG : M.group.FG)
    (L : DiscLine) (hL : L ∈ nielsenBoundaryDiscLineFamily (originalHyperbolicDiscGroup M) hNE)
    (w : extendedUnitDisc) (hw : w ∈ fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE)
    (hcontained : M.discCover '' nielsenOriginalClosedFunnel
      (originalHyperbolicDiscGroup M) L w ⊆ range j) :
    OriginalHasFunnelEnd G := by
  let := G.metric.replaceTopology G.topology_eq
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  let D := originalHyperbolicDiscGroup M
  obtain ⟨q₀, hq₀, htrace₀⟩ :=
    nielsenBoundaryLine_original_simple_closed_geodesic D M.no_elliptic hNE hFG L hL
  obtain ⟨q, hq, _hqpoint, hqtrace, _hqlength⟩ :=
    q₀.exists_simple_homeomorphic_image hq₀ M M.homeomorph.symm (fun _ => rfl)
  have hqaxis : range q.curve = M.discCover '' (D.finiteCoordinate.symm '' L.carrier) := by
    rw [hqtrace, htrace₀]
    change M.homeomorph.symm '' (mobiusDomainProjection D.domain '' _) =
      (M.homeomorph.symm ∘ mobiusDomainProjection D.domain) '' _
    rw [image_comp]
  obtain ⟨cY, hcYinj, hcYrange, _hclock⟩ := q.exists_constantSpeed_circle hq
  have hcYtrace : range cY = M.discCover '' (D.finiteCoordinate.symm '' L.carrier) :=
    hcYrange.trans hqaxis
  have haxisF : D.finiteCoordinate.symm '' L.carrier ⊆ nielsenOriginalClosedFunnel D L w := by
    intro z hz
    exact ((nielsenOriginalClosedFunnel_inter_core_closure D hNE L hL w hw).symm ▸ hz).1
  have hcYj (z : Circle) : cY z ∈ range j :=
    hcontained ((image_mono haxisF) (hcYtrace ▸ mem_range_self z))
  let H : S ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let c : C(Circle, S) :=
    ⟨fun z => H.symm ⟨cY z, hcYj z⟩,
      H.symm.continuous.comp (cY.continuous.subtype_mk _)⟩
  have hcj (z : Circle) : j (c z) = cY z :=
    congrArg Subtype.val (H.apply_symm_apply ⟨cY z, hcYj z⟩)
  have hcrange : j '' range c = range cY := by
    rw [← range_comp]
    exact congrArg range (funext hcj)
  have hcpre : j ⁻¹' range cY = range c := by
    rw [← hcrange, hj.injective.preimage_image]
  have hcinj : Function.Injective c := by
    intro z v hzv
    apply hcYinj
    rw [← hcj, ← hcj, hzv]
  have hcclosed : IsClosedEmbedding c := c.continuous.isClosedEmbedding hcinj
  have hcgeo : OriginalGeodesicCircleImage G c :=
    originalGeodesicCircleImage_of_isometric_embedding G M j hj.isEmbedding hmetric q hq c
      ((congrArg range (funext hcj)).trans hcYrange)
  let Q : Set Y := M.homeomorph ⁻¹' projectedNielsenFunnelInterior D L w
  have hgeo := projectedNielsenFunnelInterior_geometry D hNE L hL w hw
  have hQ : IsOpen Q := hgeo.1.preimage M.homeomorph.continuous
  have hQc : IsConnected Q := by
    have he : Q = M.homeomorph.symm '' projectedNielsenFunnelInterior D L w :=
      (congrFun M.homeomorph.image_symm _).symm
    rw [he]
    exact hgeo.2.image _ M.homeomorph.symm.continuous.continuousOn
  have hQconn : IsPathConnected Q := hQ.isConnected_iff_isPathConnected.mp hQc
  obtain ⟨z₀, hz₀⟩ := (nielsenOriginalOpenFunnel_geometry D hNE L hL w hw).1
  let z : extendedUnitDisc := z₀
  have hz : z ∈ nielsenOriginalOpenFunnel D L w := hz₀
  have hzQ : M.discCover z ∈ Q := by
    change M.homeomorph (M.discCover z) ∈ projectedNielsenFunnelInterior D L w
    rw [show M.homeomorph (M.discCover z) = mobiusDomainProjection D.domain z from
      M.homeomorph.apply_symm_apply _]
    exact nielsenOriginalOpenFunnel_projection D hNE L hL w hw ▸
      mem_image_of_mem (mobiusDomainProjection D.domain) hz
  let s : M.discCover ⁻¹' Q := ⟨z, hzQ⟩
  have hpre : M.discCover ⁻¹' Q =
      mobiusDomainProjection D.domain ⁻¹' projectedNielsenFunnelInterior D L w := by
    ext a
    change M.homeomorph (M.discCover a) ∈ projectedNielsenFunnelInterior D L w ↔ _
    rw [show M.homeomorph (M.discCover a) = mobiusDomainProjection D.domain a from
      M.homeomorph.apply_symm_apply _]
    rfl
  have hchosen : connectedComponentIn (M.discCover ⁻¹' Q) s.val =
      nielsenOriginalOpenFunnel D L w :=
    (congrArg (fun T : Set extendedUnitDisc => connectedComponentIn T z) hpre).trans
      (nielsenOriginalOpenFunnel_covering_component D hNE L hL w hw z hz)
  have hfullimage (T : Set extendedUnitDisc) :
      M.homeomorph '' (M.discCover '' T) = mobiusDomainProjection D.domain '' T := by
    rw [image_image]
    congr 1
    funext a
    exact M.homeomorph.apply_symm_apply _
  have hdiff : Q = (M.discCover '' nielsenOriginalClosedFunnel D L w) \ range cY := by
    apply M.homeomorph.injective.image_injective
    rw [M.homeomorph.surjective.image_preimage, image_sdiff M.homeomorph.injective,
      hcYtrace, hfullimage, hfullimage]
    rfl
  have hQj : Q ⊆ range j := by rw [hdiff]; exact sdiff_subset.trans hcontained
  let P : Set S := j ⁻¹' Q
  let E : P ≃ₜ Q := hj.isEmbedding.homeomorphOfSubsetRange hQj
  have hE (a : P) : (E a).val = j a.val := rfl
  have hP : IsOpen P := hQ.preimage hj.continuous
  have hPconn : IsPathConnected P := by
    let : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.mp hQconn
    let : PathConnectedSpace P := E.symm.pathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hPdiff : P = j ⁻¹' (M.discCover '' nielsenOriginalClosedFunnel D L w) \ range c := by
    change j ⁻¹' Q = _
    rw [hdiff, preimage_sdiff, hcpre]
  have hPA : P ⊆ (range c)ᶜ := by rw [hPdiff]; exact sdiff_subset_compl _ _
  have hclosed := originalNielsenFunnel_projectedClosedLift_isClosed M hNE L hL w hw Q s hchosen
  have hFclosed : IsClosed (M.discCover '' nielsenOriginalClosedFunnel D L w) := by
    have h := hclosed
    rw [hubbardClosedLift, hchosen,
      (nielsenOriginalOpenFunnel_geometry D hNE L hL w hw).2.2.2.1] at h
    exact h
  have hrelative : IsClopen ((Subtype.val : ((range c)ᶜ : Set S) → S) ⁻¹' P) := by
    refine ⟨?_, hP.preimage continuous_subtype_val⟩
    have he : (Subtype.val : ((range c)ᶜ : Set S) → S) ⁻¹' P =
        Subtype.val ⁻¹' (j ⁻¹' (M.discCover '' nielsenOriginalClosedFunnel D L w)) := by
      ext a
      rw [hPdiff]
      exact ⟨fun h => h.1, fun h => ⟨h, a.property⟩⟩
    rw [he]
    exact (hFclosed.preimage hj.continuous).preimage continuous_subtype_val
  let x : P := E.symm ⟨M.discCover z, hzQ⟩
  have hcomponent : connectedComponentIn (range c)ᶜ x.val = P := by
    apply subset_antisymm
    · rw [connectedComponentIn_eq_image (hPA x.property)]
      rintro a ⟨v, hv, rfl⟩
      exact hrelative.connectedComponent_subset x.property hv
    · exact hPconn.isConnected.isPreconnected.subset_connectedComponentIn x.property hPA
  obtain ⟨hconv, hstandard⟩ :=
    originalNielsenFunnel_standard_completion M hNE hFG L hL w hw Q s hQ hQconn hchosen
  let W := hubbardConvexCutCompletion M Q s hQ hQconn hconv
  have hW := originalNielsenFunnel_completed_projection_isClosedEmbedding M hNE L hL w hw Q s hchosen W
  obtain ⟨V, hV, ec, hec, hproj⟩ := exists_originalEmbeddedIntrinsicCompletion G M j hj E hE
    (fun a b => hmetric a.val b.val) s hQ hQconn hconv hclosed W hW
  let := V.completedMetric
  let := W.cutMetric
  have hrange : ec '' range V.inclusion = range W.inclusion := by
    rw [← range_comp]
    have he : ec ∘ V.inclusion = W.inclusion ∘ E := funext hec
    rw [he, range_comp, E.surjective.range_eq, image_univ]
  obtain ⟨ρ, hρ, Mρ, ea, hdistance, hopen⟩ := hstandard
  let e : V.Completed ≃ₜ hubbardHalfAnnulus ρ := ec.toHomeomorph.trans ea
  have hdist : ∀ a b : V.Completed, edist a b =
      hubbardPieceLengthInf Mρ (hubbardHalfAnnulus ρ) (e a) (e b) :=
    fun a b => (ec.isometry a b).symm.trans (hdistance (ec a) (ec b))
  have hopen' : e '' range V.inclusion = {v | ρ < ‖v.val.val‖} := by
    change (ea ∘ ec) '' range V.inclusion = _
    rw [image_comp, hrange]
    exact hopen
  have hboundary : V.project '' (range V.inclusion)ᶜ = range c := by
    apply hj.injective.image_injective
    rw [hcrange, image_image]
    have hc : ec '' (range V.inclusion)ᶜ = (range W.inclusion)ᶜ := by
      change ec.toHomeomorph '' (range V.inclusion)ᶜ = _
      rw [ec.toHomeomorph.image_compl]
      exact congrArg compl hrange
    have he : (fun x => j (V.project x)) = W.projection ∘ ec := funext hproj
    rw [he, image_comp, hc]
    exact (originalNielsenFunnel_completed_boundary M hNE L hL w hw Q s hQ hchosen W).trans hcYtrace.symm
  have hdata : ∃ V : OriginalIntrinsicCutCompletion G P, IsClosedEmbedding V.project ∧
      ∃ ρ : ℝ, ∃ hρ : 1 < ρ,
        ∃ Mρ : HyperbolicSurfaceModel (roundAnnulusSurface (ρ ^ 2)
          (one_lt_pow₀ hρ (by decide : (2 : ℕ) ≠ 0))),
        ∃ e : V.Completed ≃ₜ hubbardHalfAnnulus ρ,
          (let := V.completedMetric; ∀ a b : V.Completed, edist a b =
            hubbardPieceLengthInf Mρ (hubbardHalfAnnulus ρ) (e a) (e b)) ∧
          e '' range V.inclusion = {v | ρ < ‖v.val.val‖} ∧
          V.project '' (range V.inclusion)ᶜ = range c :=
    ⟨V, hV, ρ, hρ, Mρ, e, hdist, hopen', hboundary⟩
  rw [← hcomponent] at hdata
  exact ⟨c, hcclosed, hcgeo, x.val, hPA x.property, hdata⟩

end LowDimensionalTopology.Geometry.Surfaces
