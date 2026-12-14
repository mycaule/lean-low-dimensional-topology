module
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.ProjectedFunnelCoreCut
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.NativeHalfPlaneComponents

/-!
# Actual open sides and covering components of canonical Nielsen funnels

Removing the original whole boundary axis produces a nonempty open convex
half-plane. Its image in the same whole-group quotient is an actual component
of the complement of the entire native frontier. The chosen native covering
component and its closure remain the literal original open and closed sides;
the exact open-side stabilizer is the exact whole-axis stabilizer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Complex.UnitDisc Pointwise
namespace LowDimensionalTopology.Geometry.Fuchsian
open Hyperbolic

set_option backward.isDefEq.respectTransparency false in
/-- The actual off-axis side of a Nielsen gap is a nonempty open convex half-plane. -/
theorem nielsenGap_openFunnel_geometry (G : NielsenHalfPlaneGap) :
    let T : Set ℍ := {z | G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)}
    T.Nonempty ∧ IsOpen T ∧ HConvex T ∧
      closure T = nielsenGapClosedFunnel G ∧
      T = nielsenGapClosedFunnel G \ G.line.carrier := by
  dsimp only
  have hm : G.cutNormal ≠ 0 := by
    intro h
    have hh := G.cut_regular.1
    rw [h, norm_zero] at hh
    exact (abs_nonneg _).not_gt hh
  have hn : ({z : ℍ | G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)}).Nonempty := by
    by_contra h
    have hle : ∀ z : ℍ, inner ℝ G.cutNormal (halfPlaneKleinCoordinate z) ≤ G.cutThreshold := by
      intro z
      exact le_of_not_gt (fun hz => h ⟨z, hz⟩)
    obtain ⟨γ, hγ, hγrange⟩ := G.line.exists_isometric_param
    have hz : γ 0 ∈ G.line.carrier := hγrange ▸ mem_range_self 0
    have hcut : {z : ℍ | inner ℝ G.cutNormal (halfPlaneKleinCoordinate z) ≤ G.cutThreshold} = univ :=
      Set.eq_univ_of_forall hle
    exact native_support_closed_cut_not_nhds hm _ (γ 0) ((G.cut_line_iff _).mp hz)
      (by rw [hcut]; exact univ_mem)
  obtain ⟨u, hu⟩ := hn
  have hside : openHHalfPlane G.line u =
      {z : ℍ | G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)} :=
    native_open_halfPlane_eq_gt G.line _ _ G.cut_line_iff u hu
  have huL : u ∉ G.line.carrier := fun h => hu.ne' ((G.cut_line_iff _).mp h)
  have hc : Continuous (fun z : ℍ => inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)) :=
    continuous_const.inner isOpenEmbedding_halfPlaneKleinCoordinate.continuous
  refine ⟨⟨u, hu⟩, isOpen_lt continuous_const hc, hside ▸ openHHalfPlane_hConvex G.line u huL, ?_, ?_⟩
  · rw [← hside]
    change closedHHalfPlane G.line u = _
    rw [native_closed_halfPlane_eq_ge G.line _ _ hm G.cut_line_iff u hu]
    ext z
    change G.cutThreshold ≤ inner ℝ G.cutNormal (halfPlaneKleinCoordinate z) ↔ z ∉ G.keptSide
    rw [← G.cut_keptSide, not_lt]
  · ext z
    change G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z) ↔
      z ∉ G.keptSide ∧ z ∉ G.line.carrier
    rw [← G.cut_keptSide, G.cut_line_iff, not_lt]
    exact ⟨fun h => ⟨h.le, h.ne'⟩, fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The genuine native open side, before passing to the whole-group quotient. -/
def nielsenOriginalOpenFunnel {H : Subgroup Mobius.complexMobiusGroup}
    (P : UnitDiscFuchsianGroup H) (L : DiscLine) (w : P.domain.carrier) : Set P.domain.carrier :=
  nielsenOriginalClosedFunnel P L w \ (P.finiteCoordinate.symm '' L.carrier)

set_option backward.isDefEq.respectTransparency false in
/-- Both the open side and its closure are the original sides in the actual Nielsen chart. -/
theorem nielsenOriginalOpenFunnel_geometry
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) :
    (nielsenOriginalOpenFunnel P L w).Nonempty ∧
      IsOpen (nielsenOriginalOpenFunnel P L w) ∧
      IsConnected (nielsenOriginalOpenFunnel P L w) ∧
      closure (nielsenOriginalOpenFunnel P L w) = nielsenOriginalClosedFunnel P L w ∧
      HConvex (nielsenHalfPlaneChart P hNE '' nielsenOriginalOpenFunnel P L w) := by
  obtain ⟨G, hG, hGL⟩ := hL
  let E := nielsenHalfPlaneChart P hNE
  have hline : E '' (P.finiteCoordinate.symm '' L.carrier) = G.line.carrier := by
    rw [← hGL, image_image, image_image]
    simp only [Homeomorph.symm_apply_apply]
    change E '' E.symm '' G.line.carrier = _
    rw [image_image]
    simp only [Homeomorph.apply_symm_apply, Set.image_id']
  have hclosed : E '' nielsenOriginalClosedFunnel P L w = nielsenGapClosedFunnel G :=
    nielsenOriginalClosedFunnel_chart P hNE L G hG hGL w hw
  have hopen : E '' nielsenOriginalOpenFunnel P L w =
      {z : ℍ | G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)} := by
    rw [nielsenOriginalOpenFunnel, image_sdiff E.injective, hclosed, hline]
    exact (nielsenGap_openFunnel_geometry G).2.2.2.2.symm
  obtain ⟨hne, hop, hcv, hcl, _⟩ := nielsenGap_openFunnel_geometry G
  have hn : (nielsenOriginalOpenFunnel P L w).Nonempty := by
    exact image_nonempty.mp (hopen.symm ▸ hne)
  refine ⟨hn, E.isOpen_image.mp (hopen.symm ▸ hop), ?_, ?_, hopen.symm ▸ hcv⟩
  · exact ⟨hn, E.isEmbedding.isInducing.isPreconnected_image.mp (hopen.symm ▸ hcv.isPreconnected)⟩
  · apply E.injective.image_injective
    rw [E.image_closure, hopen, hcl, hclosed]

set_option backward.isDefEq.respectTransparency false in
/-- The off-axis image is exactly the native open side; no other lift of an
axis can occur in its interior. -/
theorem nielsenOriginalOpenFunnel_projection
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) :
    Surfaces.mobiusDomainProjection P.domain '' nielsenOriginalOpenFunnel P L w =
      projectedNielsenFunnelInterior P L w := by
  have hcut := nielsenOriginalClosedFunnel_inter_core_closure P hNE L hL w hw
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨y, hy, hxy⟩
    have hyC : y ∈ closure (fuchsianNielsenCore P hNE) := ((hcut.symm ▸ hy) :
      y ∈ nielsenOriginalClosedFunnel P L w ∩ closure (fuchsianNielsenCore P hNE)).2
    obtain ⟨g, hg⟩ := Quotient.exact hxy.symm
    have hxC : x ∈ closure (fuchsianNielsenCore P hNE) := by
      rw [← fuchsianNielsenCore_smul_closure P hNE g]
      exact ⟨y, hyC, hg⟩
    exact hx.2 (hcut ▸ ⟨hx.1, hxC⟩)
  · rintro q ⟨⟨x, hx, rfl⟩, hnot⟩
    exact ⟨x, ⟨hx, fun hxL => hnot ⟨x, hxL, rfl⟩⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual projected off-core side is open, nonempty and connected. -/
theorem projectedNielsenFunnelInterior_geometry
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) :
    IsOpen (projectedNielsenFunnelInterior P L w) ∧
      IsConnected (projectedNielsenFunnelInterior P L w) := by
  have hg := nielsenOriginalOpenFunnel_geometry P hNE L hL w hw
  rw [← nielsenOriginalOpenFunnel_projection P hNE L hL w hw]
  exact ⟨(Surfaces.mobiusDomainProjection_isOpenQuotientMap P.domain).isOpenMap _ hg.2.1,
    hg.2.2.1.image _ (Surfaces.mobiusDomainProjection_isOpenQuotientMap P.domain).continuous.continuousOn⟩

set_option backward.isDefEq.respectTransparency false in
private theorem component_eq_of_relative_clopen {X : Type*} [TopologicalSpace X]
    {A T : Set X} (hTA : T ⊆ A) (hTc : IsPreconnected T)
    (hrel : IsClopen ((Subtype.val : A → X) ⁻¹' T)) (x : X) (hx : x ∈ T) :
    connectedComponentIn A x = T := by
  apply subset_antisymm
  · rw [connectedComponentIn_eq_image (hTA hx)]
    rintro y ⟨v, hv, rfl⟩
    exact hrel.connectedComponent_subset (show (⟨x, hTA hx⟩ : A).val ∈ T from hx) hv
  · exact hTc.subset_connectedComponentIn hx hTA

set_option backward.isDefEq.respectTransparency false in
/-- The original axis is precisely the part of the projected closed side on
any projected native frontier, including every boundary point. -/
theorem projectedNielsenClosedFunnel_inter_frontier
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) :
    projectedNielsenClosedFunnel P L w ∩
        (Surfaces.mobiusDomainProjection P.domain '' frontier (fuchsianNielsenCore P hNE)) =
      Surfaces.mobiusDomainProjection P.domain '' (P.finiteCoordinate.symm '' L.carrier) := by
  apply subset_antisymm
  · rintro q ⟨hqF, x, hx, hxq⟩
    exact (nielsenOriginalClosedFunnel_projection_inter_core P hNE L hL w hw) ▸
      ⟨hqF, x, frontier_subset_closure hx, hxq⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxl : P.finiteCoordinate x ∈ L.carrier := by
      obtain ⟨a, ha, hax⟩ := hx
      simpa only [← hax, P.finiteCoordinate.apply_symm_apply] using ha
    obtain ⟨y, hy, hyx⟩ := nielsenBoundaryDiscLineFamily_subset_frontier P hNE L hL hxl
    have hxy : y = x := P.finiteCoordinate.injective hyx
    have hxF : x ∈ nielsenOriginalClosedFunnel P L w :=
      ((nielsenOriginalClosedFunnel_inter_core_closure P hNE L hL w hw).symm ▸ hx).1
    exact ⟨⟨x, hxF, rfl⟩, x, hxy ▸ hy, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The projected open side is an actual component of the complement of the
entire projected native frontier, rather than only a connected subset. -/
theorem projectedNielsenFunnelInterior_component
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE)
    (x : Surfaces.MobiusDomainQuotient P.domain) (hx : x ∈ projectedNielsenFunnelInterior P L w) :
    connectedComponentIn
      (Surfaces.mobiusDomainProjection P.domain '' frontier (fuchsianNielsenCore P hNE))ᶜ x =
      projectedNielsenFunnelInterior P L w := by
  let A := (Surfaces.mobiusDomainProjection P.domain '' frontier (fuchsianNielsenCore P hNE))ᶜ
  have hFA := projectedNielsenClosedFunnel_inter_frontier P hNE L hL w hw
  have hTA : projectedNielsenFunnelInterior P L w ⊆ A := by
    intro y hy hyA
    exact hy.2 (hFA ▸ ⟨hy.1, hyA⟩)
  have hrelative : (Subtype.val : A → Surfaces.MobiusDomainQuotient P.domain) ⁻¹'
      projectedNielsenFunnelInterior P L w =
      Subtype.val ⁻¹' projectedNielsenClosedFunnel P L w := by
    ext y
    constructor
    · exact fun h => h.1
    · intro hy
      refine ⟨hy, ?_⟩
      intro hyaxis
      have hfront := ((hFA.symm ▸ hyaxis) : y.val ∈ projectedNielsenClosedFunnel P L w ∩
        (Surfaces.mobiusDomainProjection P.domain '' frontier (fuchsianNielsenCore P hNE))).2
      exact y.property hfront
  have hg := projectedNielsenFunnelInterior_geometry P hNE L hL w hw
  apply component_eq_of_relative_clopen hTA hg.2.isPreconnected _ x hx
  refine ⟨?_, hg.1.preimage continuous_subtype_val⟩
  rw [hrelative]
  exact (nielsenOriginalClosedFunnel_projection_isClosed P hNE L hL w hw).preimage continuous_subtype_val

set_option backward.isDefEq.respectTransparency false in
/-- The selected native open side is the actual covering component above
its whole projected side; this identifies the cut's literal chosen lift. -/
theorem nielsenOriginalOpenFunnel_covering_component
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE)
    (x : P.domain.carrier) (hx : x ∈ nielsenOriginalOpenFunnel P L w) :
    connectedComponentIn (Surfaces.mobiusDomainProjection P.domain ⁻¹'
      projectedNielsenFunnelInterior P L w) x = nielsenOriginalOpenFunnel P L w := by
  let A := Surfaces.mobiusDomainProjection P.domain ⁻¹' projectedNielsenFunnelInterior P L w
  have hTA : nielsenOriginalOpenFunnel P L w ⊆ A := by
    intro z hz
    change Surfaces.mobiusDomainProjection P.domain z ∈ projectedNielsenFunnelInterior P L w
    exact (nielsenOriginalOpenFunnel_projection P hNE L hL w hw) ▸
      mem_image_of_mem (Surfaces.mobiusDomainProjection P.domain) hz
  have hrelative : (Subtype.val : A → P.domain.carrier) ⁻¹' nielsenOriginalOpenFunnel P L w =
      Subtype.val ⁻¹' nielsenOriginalClosedFunnel P L w := by
    ext z
    constructor
    · exact fun h => h.1
    · intro hz
      exact ⟨hz, fun haxis => z.property.2 ⟨z.val, haxis, rfl⟩⟩
  have hg := nielsenOriginalOpenFunnel_geometry P hNE L hL w hw
  apply component_eq_of_relative_clopen hTA hg.2.2.1.isPreconnected _ x hx
  refine ⟨?_, hg.2.1.preimage continuous_subtype_val⟩
  rw [hrelative]
  exact (nielsenOriginalClosedFunnel_isClosed P hNE L hL w hw).preimage continuous_subtype_val

set_option backward.isDefEq.respectTransparency false in
/-- The native closed side has exactly the original off-axis side as interior. -/
theorem nielsenGapClosedFunnel_interior (G : NielsenHalfPlaneGap) :
    interior (nielsenGapClosedFunnel G) =
      {z : ℍ | G.cutThreshold < inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)} := by
  have hm : G.cutNormal ≠ 0 := by
    intro h
    have hh := G.cut_regular.1
    rw [h, norm_zero] at hh
    exact (abs_nonneg _).not_gt hh
  have hc : Continuous (fun z : ℍ => inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)) :=
    continuous_const.inner isOpenEmbedding_halfPlaneKleinCoordinate.continuous
  have he : nielsenGapClosedFunnel G =
      (fun z : ℍ => inner ℝ G.cutNormal (halfPlaneKleinCoordinate z)) ⁻¹' Ici G.cutThreshold := by
    ext z
    change z ∉ G.keptSide ↔ _
    rw [← G.cut_keptSide, not_lt]
    rfl
  rw [he, ← (native_support_isOpenMap hm).preimage_interior_eq_interior_preimage hc,
    interior_Ici]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original closed funnel is regular closed with this precise open side. -/
theorem nielsenOriginalClosedFunnel_interior
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) :
    interior (nielsenOriginalClosedFunnel P L w) = nielsenOriginalOpenFunnel P L w := by
  obtain ⟨G, hG, hGL⟩ := hL
  let E := nielsenHalfPlaneChart P hNE
  have hline : E '' (P.finiteCoordinate.symm '' L.carrier) = G.line.carrier := by
    rw [← hGL, image_image, image_image]
    simp only [Homeomorph.symm_apply_apply]
    change E '' E.symm '' G.line.carrier = _
    rw [image_image]
    simp only [Homeomorph.apply_symm_apply, Set.image_id']
  apply E.injective.image_injective
  rw [E.image_interior, nielsenOriginalClosedFunnel_chart P hNE L G hG hGL w hw,
    nielsenGapClosedFunnel_interior, nielsenOriginalOpenFunnel, image_sdiff E.injective,
    nielsenOriginalClosedFunnel_chart P hNE L G hG hGL w hw, hline]
  exact (nielsenGap_openFunnel_geometry G).2.2.2.2

set_option backward.isDefEq.respectTransparency false in
/-- Its exact open-side stabilizer is the exact stabilizer of the same whole axis. -/
theorem nielsenOriginalOpenFunnel_invariant_iff_axis
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) (g : H) :
    g • nielsenOriginalOpenFunnel P L w = nielsenOriginalOpenFunnel P L w ↔
      g • (P.finiteCoordinate.symm '' L.carrier) = P.finiteCoordinate.symm '' L.carrier := by
  have hcl := (nielsenOriginalOpenFunnel_geometry P hNE L hL w hw).2.2.2.1
  have hint := nielsenOriginalClosedFunnel_interior P hNE L hL w hw
  rw [← nielsenOriginalClosedFunnel_invariant_iff_axis P hNE L hL w hw g]
  constructor
  · intro h
    change (Homeomorph.smul g) '' nielsenOriginalClosedFunnel P L w = _
    rw [← hcl, (Homeomorph.smul g).image_closure]
    exact congrArg closure h
  · intro h
    change (Homeomorph.smul g) '' nielsenOriginalOpenFunnel P L w = _
    rw [← hint, (Homeomorph.smul g).image_interior]
    exact congrArg interior h

set_option backward.isDefEq.respectTransparency false in
/-- The actual native open funnel is convex in the original geometric domain,
with the true Nielsen chart supplying the computation. -/
theorem nielsenOriginalOpenFunnel_hyperbolicallyConvex
    {H : Subgroup Mobius.complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) :
    P.asFuchsianDisc.HyperbolicallyConvex (Subtype.val '' nielsenOriginalOpenFunnel P L w) := by
  let q := P.asFuchsianDisc.nielsenArcNormalizer hNE
  have hq : q.val '' P.asFuchsianDisc.carrier = openHalfPlaneSet :=
    P.asFuchsianDisc.nielsenArcNormalizer_image hNE
  rw [P.asFuchsianDisc.hyperbolicallyConvex_iff_chart q hq _ (by
    rintro _ ⟨x, _, rfl⟩
    exact x.property)]
  have he : nielsenModelCoordinateSet q (Subtype.val '' nielsenOriginalOpenFunnel P L w) =
      nielsenHalfPlaneChart P hNE '' nielsenOriginalOpenFunnel P L w := by
    ext z
    constructor
    · rintro ⟨p, ⟨x, hx, rfl⟩, hp⟩
      refine ⟨x, hx, ?_⟩
      apply nielsen_halfPlanePoint_isOpenEmbedding.injective
      exact (geometricHalfPlaneChart_extended P.asFuchsianDisc q hq x).trans hp
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨x, hx, rfl⟩, (geometricHalfPlaneChart_extended P.asFuchsianDisc q hq x).symm⟩
  rw [he]
  exact (nielsenOriginalOpenFunnel_geometry P hNE L hL w hw).2.2.2.2

end LowDimensionalTopology.Geometry.Fuchsian
