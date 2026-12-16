module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHubbardIntrinsicCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFunnelStandardCompletion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFunnelStandardCompletion

/-!
# A canonical funnel in the original uniform intrinsic-completion contract

Actual stability of the closed canonical side prevents distinct completed-cut
points from merging in the original surface. The proved original range
quotient gives the true ambient subspace topology, so its projection is a
closed embedding. Its projected closed lift is genuinely closed, supplying
the original completion's full closure range. The proved all-path metric
comparison and genuine uniform-completion isometry then transport the same
standard half-annulus metric, actual open range and whole retained axis into
the original intrinsic-cut contract. Only matching original point distances
with the given model are required; no length-infimum or completion certificate
is supplied.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology UniformSpace
open scoped UpperHalfPlane Pointwise ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Mobius DiscreteGroups.Action
open LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (hNE : DiscreteGroups.IsNonElementary M.group)
  (L : DiscLine) (hL : L ∈ nielsenBoundaryDiscLineFamily (originalHyperbolicDiscGroup M) hNE)
  (w : extendedUnitDisc) (hw : w ∈ fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE)
  (P : Set X) (s : M.discCover ⁻¹' P)
  (hchosen : connectedComponentIn (M.discCover ⁻¹' P) s.val =
    nielsenOriginalOpenFunnel (originalHyperbolicDiscGroup M) L w)
include hNE hL hw hchosen

set_option backward.isDefEq.respectTransparency false in
/-- The actual closed lift of the chosen canonical exterior has closed image
in the same original surface. This supplies the original completion range. -/
theorem originalNielsenFunnel_projectedClosedLift_isClosed :
    IsClosed (M.discCover '' hubbardClosedLift M P s) := by
  rw [hubbardClosedLift, hchosen,
    (nielsenOriginalOpenFunnel_geometry (originalHyperbolicDiscGroup M) hNE L hL w hw).2.2.2.1]
  change IsClosed ((M.homeomorph.symm ∘ mobiusDomainProjection (originalHyperbolicDiscGroup M).domain) ''
    nielsenOriginalClosedFunnel (originalHyperbolicDiscGroup M) L w)
  rw [image_comp]
  exact M.homeomorph.symm.isClosedMap _
    (nielsenOriginalClosedFunnel_projection_isClosed (originalHyperbolicDiscGroup M) hNE L hL w hw)

set_option backward.isDefEq.respectTransparency false in
/-- Actual different cut points cannot merge in this original canonical
funnel: any original deck making its closed sides meet stabilizes that side. -/
theorem originalNielsenFunnel_completed_projection_injective (W : HubbardCutCompletion M P s) :
    Function.Injective W.projection := by
  let D := originalHyperbolicDiscGroup M
  have hCF : hubbardClosedLift M P s = nielsenOriginalClosedFunnel D L w := by
    rw [hubbardClosedLift, hchosen]
    exact (nielsenOriginalOpenFunnel_geometry D hNE L hL w hw).2.2.2.1
  intro a b hab
  obtain ⟨x, rfl⟩ := hubbardCutProjection_surjective M P s a
  obtain ⟨y, rfl⟩ := hubbardCutProjection_surjective M P s b
  have hxy : M.discCover x.val = M.discCover y.val :=
    (W.projection_lift x).symm.trans (hab.trans (W.projection_lift y))
  have hπ := M.homeomorph.symm.injective hxy
  obtain ⟨g, hg⟩ := Quotient.exact hπ
  have hxF : x.val ∈ nielsenOriginalClosedFunnel D L w := hCF ▸ x.property
  have hyF : y.val ∈ nielsenOriginalClosedFunnel D L w := hCF ▸ y.property
  have hmeet : (g • nielsenOriginalClosedFunnel D L w ∩ nielsenOriginalClosedFunnel D L w).Nonempty :=
    ⟨x.val, ⟨y.val, hyF, hg⟩, hxF⟩
  have hstable : g • nielsenOriginalClosedFunnel D L w = nielsenOriginalClosedFunnel D L w := by
    rcases nielsenOriginalClosedFunnel_stable D hNE L hL w hw g with he | hd
    · exact he
    · exact False.elim (hmeet.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hd))
  have hopen : g • nielsenOriginalOpenFunnel D L w = nielsenOriginalOpenFunnel D L w := by
    change (Homeomorph.smul g) '' nielsenOriginalOpenFunnel D L w = _
    rw [← nielsenOriginalClosedFunnel_interior D hNE L hL w hw, Homeomorph.image_interior]
    exact congrArg interior hstable
  have hgstab : g.val ∈ pantsNielsenStabilizer M P s := by
    refine ⟨g.property, ?_⟩
    change g.val.val '' (Subtype.val '' connectedComponentIn (M.discCover ⁻¹' P) s.val) =
      Subtype.val '' connectedComponentIn (M.discCover ⁻¹' P) s.val
    rw [hchosen]
    exact (originalSide_sphere_invariant_iff D g _).mpr hopen
  apply Quotient.sound
  exact ⟨⟨g.val, hgstab⟩, congrArg Subtype.val hg⟩

set_option backward.isDefEq.respectTransparency false in
/-- The literal canonical-funnel completion projects as a genuine closed
embedding, with the original ambient subspace topology. -/
theorem originalNielsenFunnel_completed_projection_isClosedEmbedding
    (W : HubbardCutCompletion M P s) : IsClosedEmbedding W.projection := by
  let D := originalHyperbolicDiscGroup M
  let F := nielsenOriginalClosedFunnel D L w
  have hCF : hubbardClosedLift M P s = F := by
    rw [hubbardClosedLift, hchosen]
    exact (nielsenOriginalOpenFunnel_geometry D hNE L hL w hw).2.2.2.1
  have hRange : range W.projection = M.discCover '' F :=
    (hubbardCut_projection_range_closedLift M P s W).trans (congrArg (Set.image M.discCover) hCF)
  let EF : F ≃ₜ hubbardClosedLift M P s := Homeomorph.setCongr hCF.symm
  let a : F → HubbardCut M P s := fun x => hubbardCutProjection M P s (EF x)
  have hp : Continuous (hubbardCutProjection M P s) := by
    change Continuous (restrictedProjection (pantsNielsenStabilizer M P s) ExtendedComplex
      (hubbardClosedLiftSphere M P s) ∘ hubbardClosedLiftSphereHomeomorph M P s)
    exact (restrictedProjection_continuous _ _ _).comp (hubbardClosedLiftSphereHomeomorph M P s).continuous
  have ha : Continuous a := hp.comp EF.continuous
  have hImage : M.homeomorph.symm '' (mobiusDomainProjection D.domain '' F) = M.discCover '' F := by
    change M.homeomorph.symm '' (mobiusDomainProjection D.domain '' F) =
      (M.homeomorph.symm ∘ mobiusDomainProjection D.domain) '' F
    rw [image_comp]
  let e : (mobiusDomainProjection D.domain '' F) ≃ₜ range W.projection :=
    ((M.homeomorph.symm.image (mobiusDomainProjection D.domain '' F)).trans
      (Homeomorph.setCongr hImage)).trans (Homeomorph.setCongr hRange.symm)
  let q : F → range W.projection := e ∘ nielsenClosedFunnelRangeProjection D L w
  have hq : IsQuotientMap q := e.isQuotientMap.comp
    (nielsenClosedFunnelRangeProjection_isOpenQuotientMap D hNE L hL w hw).isQuotientMap
  let f : HubbardCut M P s → range W.projection := fun x => ⟨W.projection x, ⟨x, rfl⟩⟩
  have hf : Continuous f := W.projection.continuous.subtype_mk _
  have hcomp : f ∘ a = q := by
    funext x
    apply Subtype.ext
    exact W.projection_lift (EF x)
  have hquot : IsQuotientMap f := IsQuotientMap.of_comp ha hf (hcomp.symm ▸ hq)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact originalNielsenFunnel_completed_projection_injective M hNE L hL w hw P s hchosen W
      (congrArg Subtype.val hxy)
  let H := (Equiv.ofBijective f ⟨hinj, hquot.surjective⟩).toHomeomorphOfContinuousOpen hf
    (hquot.isCoinducing.isOpenMap_of_injective hinj)
  have hclosed : IsClosed (range W.projection) := by
    rw [hRange]
    have hh := originalNielsenFunnel_projectedClosedLift_isClosed M hNE L hL w hw P s hchosen
    rw [hCF] at hh
    exact hh
  exact hclosed.isClosedEmbedding_subtypeVal.comp H.isClosedEmbedding

set_option backward.isDefEq.respectTransparency false in
/-- The same actual canonical funnel has the full original uniform intrinsic
completion, a genuine closed projection, and the original standard
half-annulus metric and retained boundary. No intrinsic-length or completion
certificate is assumed on the original metric. -/
theorem originalNielsenFunnel_exists_intrinsic_halfAnnulus
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, (letI := G.metric; dist x y) = M.distance x y)
    (hFG : M.group.FG) (hP : IsOpen P) (hconn : IsPathConnected P) :
    ∃ W : OriginalIntrinsicCutCompletion G P, IsClosedEmbedding W.project ∧
      ∃ ρ : ℝ, ∃ hρ : 1 < ρ,
        ∃ Mρ : HyperbolicSurfaceModel
          (roundAnnulusSurface (ρ ^ 2) (one_lt_pow₀ hρ (by decide : (2 : ℕ) ≠ 0))),
        ∃ e : W.Completed ≃ₜ hubbardHalfAnnulus ρ,
          (letI := W.completedMetric
           ∀ a b : W.Completed, edist a b =
             hubbardPieceLengthInf Mρ (hubbardHalfAnnulus ρ) (e a) (e b)) ∧
          e '' range W.inclusion = {v | ρ < ‖v.val.val‖} ∧
          W.project '' (range W.inclusion)ᶜ =
            M.discCover '' ((originalHyperbolicDiscGroup M).finiteCoordinate.symm '' L.carrier) := by
  obtain ⟨hconv, hstandard⟩ := originalNielsenFunnel_standard_completion M hNE hFG L hL w hw
    P s hP hconn hchosen
  let Wc := hubbardConvexCutCompletion M P s hP hconn hconv
  have hclosed := originalNielsenFunnel_projectedClosedLift_isClosed M hNE L hL w hw P s hchosen
  let W := originalHubbardIntrinsicCompletion M P s G hmetric hP hconn hconv hclosed Wc
  let := Wc.cutMetric
  let := Wc.openMetric
  let := W.completedMetric
  let ec : W.Completed ≃ᵢ HubbardCut M P s := Wc.uniformCompletionIsometry
  have heincl (a : P) : ec (W.inclusion a) = Wc.inclusion a := Wc.uniformCompletionIsometry_coe a
  have hrange : ec '' range W.inclusion = range Wc.inclusion := by
    rw [← range_comp]
    exact congrArg range (funext heincl)
  obtain ⟨ρ, hρ, Mρ, ea, hdistance, hopen⟩ := hstandard
  let e : W.Completed ≃ₜ hubbardHalfAnnulus ρ := ec.toHomeomorph.trans ea
  refine ⟨W, ?_, ρ, hρ, Mρ, e, ?_, ?_, ?_⟩
  · exact (originalNielsenFunnel_completed_projection_isClosedEmbedding M hNE L hL w hw P s hchosen Wc).comp
      ec.toHomeomorph.isClosedEmbedding
  · intro a b
    exact (ec.isometry a b).symm.trans (hdistance (ec a) (ec b))
  · change (ea ∘ ec) '' range W.inclusion = _
    rw [image_comp, hrange]
    exact hopen
  · have hecompl : ec '' (range W.inclusion)ᶜ = (range Wc.inclusion)ᶜ := by
      change ec.toHomeomorph '' (range W.inclusion)ᶜ = _
      rw [ec.toHomeomorph.image_compl]
      exact congrArg compl hrange
    change (Wc.projection ∘ ec) '' (range W.inclusion)ᶜ = _
    rw [image_comp, hecompl]
    exact originalNielsenFunnel_completed_boundary M hNE L hL w hw P s hP hchosen Wc

end LowDimensionalTopology.Geometry.Surfaces
