module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.AdaptedFrame
public import Mathlib.LinearAlgebra.Projectivization.Action

@[expose] public section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups LinearAlgebra.Projectivization

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

noncomputable section

def parameterPoint (t : ℝ) : ℙ ℝ Line :=
  Projectivization.mk ℝ (param t) fun h => one_ne_zero (show (1 : ℝ) = 0 from congrFun h 1)

theorem projective_action_parameter (M : SL(2, ℝ)) (t : ℝ)
    (hd : (M : Mat).mulVec (param t) 1 ≠ 0) :
    (M : PSL(2, ℝ)) • parameterPoint t =
      parameterPoint ((M : Mat).mulVec (param t) 0 / (M : Mat).mulVec (param t) 1) := by
  simp only [parameterPoint, ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  let v := (M : Mat).mulVec (param t)
  refine ⟨v 1, ?_⟩
  change v 1 • param (v 0 / v 1) = v
  funext i
  fin_cases i
  · change v 1 * (v 0 / v 1) = v 0
    rw [mul_comm (v 1), div_mul_cancel₀ _ hd]
  · change v 1 * 1 = v 1
    rw [mul_one]

def fourProjectionImage (E : Plane ≃ₗ[ℝ] Plane) (k m : ℝ) (M : Mat) (u : Line) : Plane :=
  let proj := fun (ell : Plane →ₗ[ℝ] ℝ) (q : Plane) =>
    centralProjection (ell.comp E.symm.toLinearMap) (E q)
  proj height (infinityCenter m (upper M)) (proj (side 1 m) vertex
    (proj height (zeroCenter k (lower M)) (proj (side 0 k) vertex (E (base u)))))

theorem four_projections_in_frame (E : Plane ≃ₗ[ℝ] Plane) {k m : ℝ}
    (hk : k ≠ 0) (hm : m ≠ 0) (M : Mat) (u : Line) :
    fourProjectionImage E k m M u = E (base ((M 1 1) ^ 2 • M.mulVec u)) := by
  simp only [fourProjectionImage, centralProjection_changeFrame, four_projections hk hm]

theorem arc_local_projectivities {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (B : HyperbolicSurfaceModel R) (L : HalfPlaneLine) {z₀ : ℍ} (hz : z₀ ∈ L.carrier)
    {O : Set ℍ} (hO : IsOpen O) (hzO : z₀ ∈ O) :
    ∃ (d : ℝ), 0 < d ∧
      let D := ball (halfPlaneKleinCoordinate z₀) d
      D ⊆ ball 0 1 ∧ halfPlaneKleinCoordinate ⁻¹' D ⊆ O ∧
        InjOn B.halfPlaneCover (halfPlaneKleinCoordinate ⁻¹' D) ∧
      ∃ (E : Plane ≃L[ℝ] Plane) (k m s r : ℝ) (N₀ N₁ : HalfPlaneLine) (G : Set PSL(2, ℝ)),
        E (base (param 1)) = (2 : ℝ) • complexAffineLift (halfPlaneKleinCoordinate z₀) ∧
        E (base ![1, 0]) ∈ finiteOver D ∧ E (base ![0, 1]) ∈ finiteOver D ∧
        (∀ z : ℍ, z ∈ L.carrier ↔ height (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) =
          0) ∧
        k ≠ 0 ∧ m ≠ 0 ∧
        (∀ z : ℍ, z ∈ N₀.carrier ↔
          side 0 k (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0) ∧
        (∀ z : ℍ, z ∈ N₁.carrier ↔
          side 1 m (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0) ∧
        projectedCarrier B.halfPlaneCover N₀ ≠ projectedCarrier B.halfPlaneCover L ∧
        projectedCarrier B.halfPlaneCover N₁ ≠ projectedCarrier B.halfPlaneCover L ∧
        projectedCarrier B.halfPlaneCover N₁ ≠ projectedCarrier B.halfPlaneCover N₀ ∧
        0 < s ∧ 0 < r ∧ closedBall (1 : ℝ) r ⊆ ball 1 s ∧
        (∀ t ∈ ball (1 : ℝ) s, E (base (param t)) ∈ finiteOver D) ∧
        Topology.IsEmbedding (fun t : ball (1 : ℝ) s => affinePoint (E (base (param t.1)))) ∧
        IsOpen G ∧ 1 ∈ G ∧ ∀ g ∈ G, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = g ∧
          centersOffLines k m (M : Mat) ∧
          ∀ t ∈ closedBall (1 : ℝ) r, admissible E D (ball 1 s) k m (M : Mat) t ∧
            g • parameterPoint t =
              parameterPoint ((M : Mat).mulVec (param t) 0 / (M : Mat).mulVec (param t) 1) ∧
            fourProjectionImage E.toLinearEquiv k m (M : Mat) (param t) =
              E (base (((M : Mat) 1 1) ^ 2 • (M : Mat).mulVec (param t))) := by
  obtain ⟨d, hd, hsub, hpre, hinj⟩ := exists_embedded_klein_ball B z₀ hO hzO
  let D := ball (halfPlaneKleinCoordinate z₀) d
  have hx : halfPlaneKleinCoordinate z₀ ∈ D := mem_ball_self hd
  obtain ⟨E, hp, he₀, he₁, hmark, hL⟩ := exists_adapted_frame L hz isOpen_ball hx
  have hbase : E (base (param 1)) ∈ finiteOver D := by
    rw [hmark]
    exact finiteOver_smul (finiteOver_lift hx) (by norm_num)
  obtain ⟨k, m, N₀, N₁, hk, hm, hn₀, hn₁, hpair, h₀, h₁, hN₀, hN₁⟩ :=
    exists_distinct_carrier_sides B L E isOpen_ball hsub hbase
  have hopen := (isOpen_finiteOver (D := D) isOpen_ball).preimage
    (E.continuous.comp (continuous_base.comp continuous_param))
  obtain ⟨s, hs, hI⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hbase)
  obtain ⟨G, r, hG, hid, hr, hJ, hg⟩ := exists_return_neighborhood E isOpen_ball isOpen_ball
    (mem_ball_self hs) hp hbase h₀ h₁
  refine ⟨d, hd, hsub, hpre, hinj, E, k, m, s, r, N₀, N₁, G, hmark, he₀, he₁, hL, hk, hm,
    hN₀, hN₁, hn₀, hn₁, hpair, hs, hr, hJ, fun _ ht => hI ht,
    isEmbedding_arcParam E (fun _ ht => (hI ht).1), hG, hid, ?_⟩
  intro g hgG
  obtain ⟨M, hMg, hM⟩ := hg g hgG
  have hseed := hM 1 (mem_closedBall_self hr.le)
  refine ⟨M, hMg, four_centers_off_lines hk hm hseed.1 hseed.2.1, fun t ht => ?_⟩
  have h := hM t ht
  refine ⟨h, ?_, four_projections_in_frame E.toLinearEquiv hk hm M (param t)⟩
  rw [← hMg]
  exact projective_action_parameter M t h.2.2.2.1

end

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
