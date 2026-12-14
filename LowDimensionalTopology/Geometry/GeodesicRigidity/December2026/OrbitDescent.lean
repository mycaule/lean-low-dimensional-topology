module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.ConicRigidity
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.PencilExtension
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.ModelCollapse
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.SurfaceDescent

/-! # From deck inclusion to preservation of the original surface distance -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces

open Collapse Envelope

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion sends the whole orbit of a base point to the orbit
of its prescribed image. No a priori domain of definition away from
the base point is needed. -/
theorem maps_orbit_of_deck_inclusion (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (A : Frame)
    (hdeck : ∀ g : S.model.halfPlaneDeckGroup, ∃ δ : T.model.halfPlaneDeckGroup,
      GloballyProportional (A * kleinDeckMatrix g.val) (kleinDeckMatrix δ.val * A))
    {z w : ℍ} (hd : projectiveAffineDenominator A.val (halfPlaneKleinCoordinate z) ≠ 0)
    (hw : halfPlaneKleinCoordinate w = projectiveAffineImage A.val (halfPlaneKleinCoordinate z)) :
    ∀ x ∈ kleinFiber S (S.model.halfPlaneCover z), projectiveAffineDenominator A.val x ≠ 0 ∧
      projectiveAffineImage A.val x ∈ kleinFiber T (T.model.halfPlaneCover w) := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨g, rfl⟩ := (S.model.halfPlaneCover_eq_iff_exists_deck z u).mp
    (show S.model.halfPlaneCover u = S.model.halfPlaneCover z from hu).symm
  obtain ⟨δ, hδ⟩ := hdeck g
  have hz : ActsAt A (kleinPoint z) (kleinPoint w) := by
    have h := mulVec_complexAffineLift A.val _ hd
    rw [← hw] at h
    exact ⟨_, hd, h⟩
  have hg : ActsAt (kleinDeckMatrix g.val) (kleinPoint z) (kleinPoint (g • z)) := by
    obtain ⟨s, hs, he⟩ := kleinDeckMatrix_column g.val z
    exact ⟨s, hs.ne', he⟩
  have hk : ActsAt (kleinDeckMatrix δ.val) (kleinPoint w) (kleinPoint (δ • w)) := by
    obtain ⟨s, hs, he⟩ := kleinDeckMatrix_column δ.val w
    exact ⟨s, hs.ne', he⟩
  have hm : ActsAt (A * kleinDeckMatrix g.val) (kleinPoint z) (kleinPoint (δ • w)) :=
    Proportional.trans (hδ (kleinPoint z)) (acts_comp hz hk)
  have hp := Proportional.mulVec A (Proportional.symm hg)
  rw [← column_mul] at hp
  obtain ⟨a, ha, he⟩ := hp.trans hm
  have he' : A.val.mulVec (complexAffineLift (halfPlaneKleinCoordinate (g • z))) =
      a • complexAffineLift (halfPlaneKleinCoordinate (δ • w)) := he
  obtain ⟨hden, him⟩ := projectiveAffineImage_eq_of_mulVec A.val ha he'
  exact ⟨hden.trans_ne ha, δ • w,
    ((T.model.halfPlaneCover_eq_iff_exists_deck w _).mpr ⟨δ, rfl⟩).symm, him.symm⟩

theorem distance_of_deck_inclusion (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X ≃ Y) (A : Frame)
    {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty) (hUd : U ⊆ ball 0 1)
    (hlocal : ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z)
    (hpres : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M)
    (hdeck : ∀ g : S.model.halfPlaneDeckGroup, ∃ δ : T.model.halfPlaneDeckGroup,
      GloballyProportional (A * kleinDeckMatrix g.val) (kleinDeckMatrix δ.val * A)) :
    ∀ x y, T.model.distance (f x) (f y) = S.model.distance x y := by
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨z, rfl⟩ := (show x ∈ range halfPlaneKleinCoordinate by
    rw [range_halfPlaneKleinCoordinate]
    exact hUd hx)
  obtain ⟨hd, w, hw, _⟩ := hlocal z hx
  have hp := maps_orbit_of_deck_inclusion S T A hdeck hd hw
  have hb := orbit_conic S T _ _ A hp
  have hi := (discForm_image A _).mpr ⟨hd, by rw [← hw]; exact mem_ball_zero_iff.mpr (klein_norm_lt w)⟩
  obtain ⟨e, he⟩ := isometry_of_conic A hb (hUd hx) hi
  apply distance_eq_of_halfPlane_isometry_lift S T f f.injective e
  intro u
  obtain ⟨v, hv, hπ⟩ := (global_projective_cover_agreement S T f f.bijective A hU ⟨_, hx⟩ hUd
    hlocal hpres u).2
  rwa [halfPlaneKleinCoordinate_injective ((he u).trans hv.symm)]

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
