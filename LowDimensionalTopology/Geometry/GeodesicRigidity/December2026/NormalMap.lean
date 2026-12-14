module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.RationalBranches
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.PencilKernels

/-! # The projective pencils on the target arc -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces ArcReturn Assembly AnalyticZeroLines Envelope Collapse

variable {L M : HalfPlaneLine}

theorem distinct_columns {a b : ℍ} (hab : a ≠ b) :
    ¬ Proportional (pointColumn a) (pointColumn b) := by
  rintro ⟨t, _, he⟩
  have ht : (1 : ℝ) = t * 1 := congrFun he 2
  rw [mul_one] at ht
  rw [← ht, one_smul] at he
  exact hab (pointColumn_injective he)

theorem moved_form_ne {Y : Type*} [TopologicalSpace Y] {R : RiemannSurface Y}
    (T : HyperbolicSurfaceModel R) (e : NativeLineChart M) (g : T.halfPlaneDeckGroup)
    {A : ℍ} (hA : T.halfPlaneCover A ∉ projectedCarrier T.halfPlaneCover M) :
    movedForm e g.val (pointColumn A) ≠ 0 := by
  intro h
  apply hA
  refine ⟨g⁻¹ • A, (movedForm_carrier e g.val _).mpr ?_, ?_⟩
  · change movedForm e g.val (pointColumn (g • (g⁻¹ • A))) = 0
    rwa [smul_inv_smul]
  · exact (T.halfPlaneCover_eq_iff_exists_deck _ _).mpr ⟨g, smul_inv_smul g A⟩

/-- The normal to the join with the projected arc endpoint depends linearly
on the homogeneous coordinates of the source point. -/
def joinMap (A : ℍ) (C : Plane →ₗ[ℝ] Plane) : Plane →ₗ[ℝ] Plane :=
  (crossProduct (pointColumn A)).comp C

theorem joinMap_normal (A : ℍ) (C : Plane →ₗ[ℝ] Plane) (x : Plane) :
    joinMap A C x ⬝ᵥ pointColumn A = 0 := by
  rw [dotProduct_comm]
  exact dot_self_cross _ _

private theorem join_injective (e : NativeLineChart M) (g : SL(2, ℝ)) {A : ℍ}
    (hA : movedForm e g (pointColumn A) ≠ 0) {v : Line}
    (h : pointColumn A ⨯₃ movedEmbed e g v = 0) : v = 0 := by
  by_contra hv
  have hi : Injective (movedEmbed e g) := (kleinDeckEquiv g).injective.comp e.embed_injective
  have hn : movedEmbed e g v ≠ 0 := fun he => hv (hi (he.trans (map_zero _).symm))
  refine cross_ne_zero (pointColumn_ne A) hn ?_ h
  rintro ⟨s, _, hs⟩
  apply hA
  have hm : movedForm e g (movedEmbed e g v) = 0 := by
    simpa [movedForm, movedEmbed] using e.embed_mem v
  rw [hs, map_smul, hm, smul_zero]

theorem joinMap_kernel (c : NativeLineChart L) (e : NativeLineChart M)
    (read : Plane →ₗ[ℝ] Line) (hr : ∀ v, c.ell v = 0 → read v = 0 → v = 0)
    {a A : ℍ} (ha : a ∉ L.carrier) (g : SL(2, ℝ)) (Q : PGL(2, ℝ))
    (hA : movedForm e g (pointColumn A) ≠ 0) (x : Plane) :
    joinMap A (endpointMap c e read a g Q) x = 0 ↔ ∃ t : ℝ, x = t • pointColumn a := by
  constructor
  · intro h
    have hm : (representative Q).val.mulVec (read (sourceColumn c a x)) = 0 :=
      join_injective e g hA h
    have hread : read (sourceColumn c a x) = 0 :=
      Matrix.mulVec_injective_of_isUnit (representative Q).isUnit (hm.trans (Matrix.mulVec_zero _).symm)
    have hp := hr _ (centralProjection_mem_ker c.ell (pointColumn a) x) hread
    have hn : c.ell (pointColumn a) ≠ 0 := fun he => ha ((c.carrier a).mpr he)
    rw [centralProjection_apply, sub_eq_zero] at hp
    exact ⟨(c.ell (pointColumn a))⁻¹ * c.ell x, by
      rw [← smul_smul, ← hp, inv_smul_smul₀ hn]⟩
  · rintro ⟨t, rfl⟩
    simp only [joinMap, endpointMap, LinearMap.comp_apply, sourceColumn,
      map_smul, centralProjection_apply, sub_self, map_zero, smul_zero]

theorem join_intersection {A B w w' y : ℍ} {C D : Plane →ₗ[ℝ] Plane} {x : Plane}
    (hC : Proportional (C x) (pointColumn w)) (hD : Proportional (D x) (pointColumn w'))
    (hm : Proportional ((pointColumn A ⨯₃ pointColumn w) ⨯₃
      (pointColumn B ⨯₃ pointColumn w')) (pointColumn y)) :
    Proportional (joinMap A C x ⨯₃ joinMap B D x) (pointColumn y) := by
  obtain ⟨s, hs, he⟩ := hC
  obtain ⟨t, ht, hf⟩ := hD
  refine Proportional.trans ⟨t * s, mul_ne_zero ht hs, ?_⟩ hm
  simp only [joinMap, LinearMap.comp_apply, he, hf, map_smul, LinearMap.smul_apply, smul_smul]

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
