module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardProjectiveFunnel
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.OpenFunnelGeometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutBoundary

/-! The actual selected lift of a canonical Nielsen funnel supplies a full
metric standard funnel in the literal Hubbard cut of the original surface. -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Pointwise
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action
open LowDimensionalTopology.Unproved.Teichmuller

set_option backward.isDefEq.respectTransparency false in
private theorem originalSide_sphere_invariant_iff
    {H : Subgroup complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (g : H) (T : Set P.domain.carrier) :
    g.val.val '' (Subtype.val '' T) = Subtype.val '' T ↔ g • T = T := by
  have he : g.val.val '' (Subtype.val '' T) = Subtype.val '' (g • T) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g • x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
  rw [he]
  exact Subtype.val_injective.image_injective.eq_iff

set_option backward.isDefEq.respectTransparency false in
/-- The true boundary of the selected open side is precisely its entire
original axis in the open disc, without any ideal boundary points. -/
theorem nielsenOriginalOpenFunnel_frontier
    {H : Subgroup complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) :
    frontier (nielsenOriginalOpenFunnel P L w) = P.finiteCoordinate.symm '' L.carrier := by
  have hg := nielsenOriginalOpenFunnel_geometry P hNE L hL w hw
  rw [frontier, hg.2.1.interior_eq, hg.2.2.2.1]
  have hsub : P.finiteCoordinate.symm '' L.carrier ⊆ nielsenOriginalClosedFunnel P L w := by
    intro x hx
    exact ((nielsenOriginalClosedFunnel_inter_core_closure P hNE L hL w hw).symm ▸ hx).1
  ext x
  change x ∈ nielsenOriginalClosedFunnel P L w ∧
    ¬ (x ∈ nielsenOriginalClosedFunnel P L w ∧ x ∉ P.finiteCoordinate.symm '' L.carrier) ↔
      x ∈ P.finiteCoordinate.symm '' L.carrier
  constructor
  · intro h
    by_contra hx
    exact h.2 ⟨h.1, hx⟩
  · intro h
    exact ⟨hsub h, fun hx => hx.2 h⟩

set_option backward.isDefEq.respectTransparency false in
/-- A canonical positive closed-funnel chart also sends the entire genuine
open side to the entire strict right half-plane. -/
theorem nielsenOriginalOpenFunnel_positive_chart
    {H : Subgroup complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H) (L : DiscLine)
    (hL : L ∈ nielsenBoundaryDiscLineFamily P hNE) (w : P.domain.carrier)
    (hw : w ∈ fuchsianNielsenCore P hNE) (q : complexMobiusGroup)
    (hq : q.val '' P.domain.carrier = openHalfPlaneSet)
    (hF : geometricHalfPlaneChart P.asFuchsianDisc q hq ''
      nielsenOriginalClosedFunnel P L w = nielsenRightFunnel) :
    geometricHalfPlaneChart P.asFuchsianDisc q hq '' nielsenOriginalOpenFunnel P L w =
      {v : ℍ | 0 < v.re} := by
  rw [← nielsenOriginalClosedFunnel_interior P hNE L hL w hw,
    Homeomorph.image_interior, hF]
  have hright : nielsenRightFunnel = UpperHalfPlane.re ⁻¹' Ici (0 : ℝ) := by
    ext v
    change 0 ≤ v.re / v.im ↔ 0 ≤ v.re
    rw [le_div_iff₀ v.im_pos, zero_mul]
  rw [hright, ← UpperHalfPlane.isOpenMap_re.preimage_interior_eq_interior_preimage
    UpperHalfPlane.continuous_re, interior_Ici]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every genuine selected canonical funnel in a finitely generated
original surface has the full original metric standard-funnel completion.
The positive normal form, group fibers, convexity and annulus are proved
from that same whole group and selected lift, rather than supplied. -/
theorem originalNielsenFunnel_standard_completion
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (hNE : DiscreteGroups.IsNonElementary M.group)
    (hFG : M.group.FG)
    (L : DiscLine) (hL : L ∈ nielsenBoundaryDiscLineFamily (originalHyperbolicDiscGroup M) hNE)
    (w : extendedUnitDisc) (hw : w ∈ fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE)
    (P : Set X) (s : M.discCover ⁻¹' P) (hP : IsOpen P) (hconn : IsPathConnected P)
    (hchosen : connectedComponentIn (M.discCover ⁻¹' P) s.val =
      nielsenOriginalOpenFunnel (originalHyperbolicDiscGroup M) L w) :
    ∃ hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s),
      HubbardHalfAnnulusAlternative (hubbardConvexCutCompletion M P s hP hconn hconv) := by
  let D := originalHyperbolicDiscGroup M
  let N := pantsNielsenExtensionModel M P s
  obtain ⟨f, hf, A, hAL⟩ := finitelyGenerated_nielsen_boundary_line_boundaryHyperbolic D hNE hFG L hL
  obtain ⟨q, l, hl, hq, _haxis, hgroup, hclosed⟩ :=
    nielsenOriginalClosedFunnel_positive_normal_form D hNE L hL w hw f hf A hAL
  have hNgroup : N.group = mobiusSetStabilizer M.group A.carrier := by
    apply Subgroup.ext
    intro g
    change (g ∈ M.group ∧ g.val '' pantsNielsenLiftCarrier M P s = pantsNielsenLiftCarrier M P s) ↔
      g ∈ M.group ∧ g.val '' A.carrier = A.carrier
    change (g ∈ M.group ∧ g.val '' (Subtype.val '' connectedComponentIn (M.discCover ⁻¹' P) s.val) =
      Subtype.val '' connectedComponentIn (M.discCover ⁻¹' P) s.val) ↔ _
    rw [hchosen, hAL]
    constructor
    · rintro ⟨hg, h⟩
      refine ⟨hg, ?_⟩
      let a : M.group := ⟨g, hg⟩
      exact (originalSide_sphere_invariant_iff D a _).mpr
        ((nielsenOriginalOpenFunnel_invariant_iff_axis D hNE L hL w hw a).mp
          ((originalSide_sphere_invariant_iff D a _).mp h))
    · rintro ⟨hg, h⟩
      refine ⟨hg, ?_⟩
      let a : M.group := ⟨g, hg⟩
      exact (originalSide_sphere_invariant_iff D a _).mpr
        ((nielsenOriginalOpenFunnel_invariant_iff_axis D hNE L hL w hw a).mpr
          ((originalSide_sphere_invariant_iff D a _).mp h))
  have hqN : q.val '' extendedUnitDisc = openHalfPlaneSet := hq
  have hcharts : geometricHalfPlaneChart (originalHyperbolicDiscGroup N).asFuchsianDisc q hqN =
      geometricHalfPlaneChart D.asFuchsianDisc q hq := by
    ext v
    apply OnePoint.coe_injective
    exact (geometricHalfPlaneChart_extended _ q hqN v).trans
      (geometricHalfPlaneChart_extended _ q hq v).symm
  apply hubbardHalfAnnulusAlternative_of_projective_normal_form M P s hP hconn q hqN l hl
  · rwa [hNgroup]
  · rw [pantsNielsenExtensionModel_preimage_kernel, hchosen, hcharts]
    exact nielsenOriginalOpenFunnel_positive_chart D hNE L hL w hw q hq hclosed

set_option backward.isDefEq.respectTransparency false in
/-- Every actual completed canonical funnel has exactly its original whole
projected axis as retained boundary, with all ambient identifications kept. -/
theorem originalNielsenFunnel_completed_boundary
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (hNE : DiscreteGroups.IsNonElementary M.group)
    (L : DiscLine) (hL : L ∈ nielsenBoundaryDiscLineFamily (originalHyperbolicDiscGroup M) hNE)
    (w : extendedUnitDisc) (hw : w ∈ fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE)
    (P : Set X) (s : M.discCover ⁻¹' P) (hP : IsOpen P)
    (hchosen : connectedComponentIn (M.discCover ⁻¹' P) s.val =
      nielsenOriginalOpenFunnel (originalHyperbolicDiscGroup M) L w)
    (W : HubbardCutCompletion M P s) :
    W.projection '' (range W.inclusion)ᶜ =
      M.discCover '' ((originalHyperbolicDiscGroup M).finiteCoordinate.symm '' L.carrier) := by
  rw [HubbardCutCompletion.boundary_projection M P s hP W, hchosen,
    nielsenOriginalOpenFunnel_frontier (originalHyperbolicDiscGroup M) hNE L hL w hw]

end LowDimensionalTopology.Geometry.Surfaces
