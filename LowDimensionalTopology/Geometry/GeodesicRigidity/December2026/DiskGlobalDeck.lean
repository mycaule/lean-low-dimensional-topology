module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskGlobalLocal

/-! # Conjugating source deck transformations into the target deck group -/

@[expose] public section
noncomputable section

open Set Function
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces Envelope Collapse

theorem deck_inclusion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    (A : Matrix3) {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty) (hUd : U ⊆ Metric.ball 0 1)
    (hlocal : ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z)
    (hpres : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) :
    ∀ g : S.model.halfPlaneDeckGroup, ∃ d : T.model.halfPlaneDeckGroup,
      GloballyProportional (A * kleinDeckMatrix g.val) (kleinDeckMatrix d.val * A) := by
  intro g
  let V := halfPlaneKleinCoordinate ''
    {z : ℍ | halfPlaneKleinCoordinate (g.val • z) ∈ U}
  have hVo : IsOpen V := isOpenEmbedding_halfPlaneKleinCoordinate.isOpenMap _
    (hU.preimage (isOpenEmbedding_halfPlaneKleinCoordinate.continuous.comp
      (isometry_smul ℍ g.val).continuous))
  have hVd : V ⊆ Metric.ball 0 1 := by
    rintro _ ⟨z, _, rfl⟩
    rw [← range_halfPlaneKleinCoordinate]
    exact mem_range_self z
  have hVn : V.Nonempty := by
    obtain ⟨q, hq⟩ := hUn
    have hqd := hUd hq
    rw [← range_halfPlaneKleinCoordinate] at hqd
    obtain ⟨z, hz⟩ := hqd
    refine ⟨halfPlaneKleinCoordinate (g.val⁻¹ • z), g.val⁻¹ • z, ?_, rfl⟩
    change halfPlaneKleinCoordinate (g.val • (g.val⁻¹ • z)) ∈ U
    simpa only [smul_inv_smul, hz] using hq
  have hlocal' (z : ℍ) (hz : halfPlaneKleinCoordinate z ∈ V) :
      ProjectiveCoverAgreementAt S T f (A * kleinDeckMatrix g.val) z := by
    obtain ⟨v, hv, he⟩ := hz
    have hvz : v = z := halfPlaneKleinCoordinate_injective he
    subst v
    obtain ⟨hd, w, hw, hπ⟩ := hlocal (g.val • z) hv
    obtain ⟨s, hs, hcol⟩ := kleinDeckMatrix_column g.val z
    let t := projectiveAffineDenominator A.val (halfPlaneKleinCoordinate (g.val • z))
    have ht : t ≠ 0 := hd
    have hmul : (A * kleinDeckMatrix g.val).val.mulVec
        (complexAffineLift (halfPlaneKleinCoordinate z)) =
        (s*t) • complexAffineLift (halfPlaneKleinCoordinate w) := by
      rw [column_mul, hcol, Matrix.mulVec_smul, mulVec_complexAffineLift A.val _ hd, ← hw,
        smul_smul]
    obtain ⟨hd', hw'⟩ := projectiveAffineImage_eq_of_mulVec _ (mul_ne_zero hs.ne' ht) hmul
    refine ⟨hd'.trans_ne (mul_ne_zero hs.ne' ht), w, hw'.symm, ?_⟩
    rw [hπ, ((S.model.mem_halfPlaneDeckGroup g.val).mp g.property z)]
  exact projectivities_of_two_disks S T f A (A * kleinDeckMatrix g.val)
    hU hVo hUn hVn hUd hVd hlocal hlocal' hpres

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
