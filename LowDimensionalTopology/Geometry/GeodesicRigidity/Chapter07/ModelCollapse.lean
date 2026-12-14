module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.KleinDeckMatrices
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.LocalProjectiveCarriers
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.ProjectiveCollapse

/-! # Single local projectivity on the actual Klein surface charts -/

@[expose] public section
noncomputable section

open Set Function
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse

open Hyperbolic Surfaces AnalyticZeroLines Envelope

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface Y}

private theorem deck_actsAt (C : HyperbolicSurfaceModel R) (g : C.halfPlaneDeckGroup) (z : ℍ) :
    ActsAt (kleinDeckMatrix g.val) (kleinPoint z) (kleinPoint (g • z)) := by
  obtain ⟨t, ht, he⟩ := kleinDeckMatrix_column g.val z
  exact ⟨t, ht.ne', he⟩

def modelDeckFamily (C : HyperbolicSurfaceModel R) : DeckFamily kleinDisc (modelProjection C) where
  matrices := range fun g : C.halfPlaneDeckGroup => kleinDeckMatrix g.val
  countable := by
    let : Countable C.halfPlaneDeckGroup := C.halfPlaneDeckGroup_countable
    exact countable_range _
  orbit := by
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩ hπ
    rw [modelProjection_kleinPoint, modelProjection_kleinPoint, C.halfPlaneCover_eq_iff_exists_deck] at hπ
    obtain ⟨g, rfl⟩ := hπ
    exact ⟨kleinDeckMatrix g.val, mem_range_self g, deck_actsAt C g z⟩
  forward := by
    rintro _ ⟨g, rfl⟩ _ ⟨z, rfl⟩
    refine ⟨kleinPoint (g • z), mem_range_self _, deck_actsAt C g z, ?_⟩
    rw [modelProjection_kleinPoint, modelProjection_kleinPoint]
    exact ((C.halfPlaneCover_eq_iff_exists_deck _ _).mpr ⟨g,rfl⟩).symm
  backward := by
    rintro _ ⟨g, rfl⟩ _ ⟨z, rfl⟩
    refine ⟨kleinPoint (g⁻¹ • z), mem_range_self _, ?_, ?_⟩
    · simpa only [smul_inv_smul] using deck_actsAt C g (g⁻¹ • z)
    · rw [modelProjection_kleinPoint, modelProjection_kleinPoint]
      exact (C.halfPlaneCover_eq_iff_exists_deck _ _).mpr ⟨g, smul_inv_smul g z⟩

def localTargetMap (C : HyperbolicSurfaceModel R) (U : Set Point) (hU : IsOpen U) (F : Point → Y)
    (hi : InjOn F U) (hl : ∀ L : AffineLine, ∃ M : HalfPlaneLine,
      ∀ x ∈ U ∩ line L, F x ∈ projectedCarrier C.halfPlaneCover M) : LocalMap Y where
  U := U
  D := kleinDisc
  openU := hU
  F := F
  π := modelProjection C
  injective := hi
  lifts := modelDeckLifts C
  deck := modelDeckFamily C
  contains := by
    intro L
    obtain ⟨M, hM⟩ := hl L
    obtain ⟨N, hN⟩ := affine_of_native M
    exact ⟨N, fun x hx => (modelCarrier_eq C hN).symm ▸ hM x hx⟩

theorem collapse_of_chord_containment (C : HyperbolicSurfaceModel R) {U : Set Point} (hU : IsOpen U)
    (F : Point → Y) (hi : InjOn F U) (hl : ∀ L : AffineLine, ∃ M : HalfPlaneLine,
      ∀ x ∈ U ∩ line L, F x ∈ projectedCarrier C.halfPlaneCover M)
    {P : Set Matrix3} (hp : P.Countable) (hc : ∀ x ∈ U, ∃ A ∈ P, ∃ y ∈ kleinDisc,
      ActsAt A x y ∧ F x = modelProjection C y) :
    ∃ A : Matrix3, ∀ x ∈ U, ∃ y ∈ kleinDisc, ActsAt A x y ∧ F x = modelProjection C y := by
  let K := localTargetMap C U hU F hi hl
  apply K.exists_single_projectivity hp
  intro x hx
  obtain ⟨A,hA,y,hy,he,hF⟩ := hc x hx
  exact mem_iUnion₂.mpr ⟨A,hA,hx,y,hy,he,hF⟩

theorem model_projective_collapse (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X ≃ Y) {U : Set Point} (hU : IsOpen U) (hUd : U ⊆ kleinDisc)
    (hemb : InjOn (modelProjection S.model) U)
    (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M)
    {P : Set Matrix3} (hP : P.Countable)
    (hcov : ∀ x ∈ U, ∃ A ∈ P, ∃ y ∈ kleinDisc, ActsAt A x y ∧
      f (modelProjection S.model x) = modelProjection T.model y) :
    ∃ A : Matrix3, ∀ z : ℍ, halfPlaneKleinCoordinate z ∈ Complex.equivRealProdCLM ⁻¹' U →
      ProjectiveCoverAgreementAt S T f A z := by
  let F := f ∘ modelProjection S.model
  have hf : InjOn F U := fun _ hx _ hy he => hemb hx hy (f.injective he)
  have hh (L : AffineLine) : ∃ M : HalfPlaneLine, ∀ x ∈ U ∩ line L,
      F x ∈ projectedCarrier T.model.halfPlaneCover M := by
    by_cases hn : (line L ∩ kleinDisc).Nonempty
    · obtain ⟨N, hN⟩ := native_of_affine hn
      obtain ⟨M, hM⟩ := hfull N
      refine ⟨M, fun x hx => ?_⟩
      rw [← hM, ← modelCarrier_eq S.model hN]
      exact ⟨modelProjection S.model x, ⟨x,⟨hx.2,hUd hx.1⟩,rfl⟩,rfl⟩
    · exact ⟨.vertical 0, fun x hx => False.elim (hn ⟨x,hx.2,hUd hx.1⟩)⟩
  obtain ⟨A, hall⟩ := collapse_of_chord_containment T.model hU F hf hh hP hcov
  refine ⟨A, fun z hz => ?_⟩
  obtain ⟨_, ⟨w,rfl⟩, ⟨t,ht,he⟩, hF⟩ := hall (kleinPoint z) hz
  have he' : A.val.mulVec (complexAffineLift (halfPlaneKleinCoordinate z)) =
      t • complexAffineLift (halfPlaneKleinCoordinate w) := he
  obtain ⟨hd, hw⟩ := projectiveAffineImage_eq_of_mulVec A.val ht he'
  refine ⟨hd.trans_ne ht, w, hw.symm, ?_⟩
  change f (modelProjection S.model (kleinPoint z)) = modelProjection T.model (kleinPoint w) at hF
  simpa only [modelProjection_kleinPoint] using hF.symm

theorem local_projectivity_of_analytic_cover {ι : Type*} [Countable ι]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    {U V : Set Point} (hU : IsOpen U) (hUd : U ⊆ kleinDisc) (hemb : InjOn (modelProjection S.model) U)
    (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) (r : ι → ProjectiveBranch)
    (hres : (Subtype.val : U → Point) ⁻¹' V ∈ residual U)
    (hcov : ∀ x ∈ U ∩ V, ∃ i, StraightRestrictions.coords.symm x ∈ (r i).domain ∧
      ∃ y ∈ kleinDisc, (r i).map (StraightRestrictions.coords.symm x) = affinePoint y ∧
        f (modelProjection S.model x) = modelProjection T.model y) :
    ∃ A : Matrix3, ∀ z : ℍ, halfPlaneKleinCoordinate z ∈ Complex.equivRealProdCLM ⁻¹' U →
      ProjectiveCoverAgreementAt S T f A z := by
  obtain ⟨_,hP,hc⟩ := model_projective_envelope S.model T.model f hU hUd hemb hfull r hres hcov
  exact model_projective_collapse S T f hU hUd hemb hfull hP hc

end LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse
