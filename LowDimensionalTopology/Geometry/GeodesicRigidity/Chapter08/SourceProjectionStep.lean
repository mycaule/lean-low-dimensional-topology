module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.ProjectionBranches

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

def nativePoint (v : Plane) : ℍ := Function.invFun halfPlaneKleinCoordinate (affinePoint v)

theorem nativePoint_klein {D : Set ℂ} (hD : D ⊆ ball 0 1) {v : Plane} (hv : v ∈ finiteOver D) :
    halfPlaneKleinCoordinate (nativePoint v) = affinePoint v := by
  apply Function.invFun_eq
  have h := hD hv.2
  rwa [← range_halfPlaneKleinCoordinate] at h

theorem finite_column {D : Set ℂ} (hD : D ⊆ ball 0 1) {v : Plane} (hv : v ∈ finiteOver D) :
    v = v 2 • pointColumn (nativePoint v) := by
  change _ = _ • complexAffineLift (halfPlaneKleinCoordinate (nativePoint v))
  rw [nativePoint_klein hD hv]
  exact column_eq_smul_affinePoint v hv.1

theorem nativePoint_smul (v : Plane) {s : ℝ} (hs : s ≠ 0) :
    nativePoint (s • v) = nativePoint v := by
  apply congrArg (Function.invFun halfPlaneKleinCoordinate)
  apply Complex.ext <;> exact mul_div_mul_left _ _ hs

structure ProjectionStep {I : Type*} (L M : HalfPlaneLine) (u v : I → ℍ) where
  center : ℍ
  center_off : center ∉ L.carrier
  input_mem : ∀ i, u i ∈ L.carrier
  output_mem : ∀ i, v i ∈ M.carrier
  input_inj : Function.Injective u
  output_inj : Function.Injective v
  connector : ∀ i, ∃ Q : HalfPlaneLine, center ∈ Q.carrier ∧ u i ∈ Q.carrier ∧ v i ∈ Q.carrier

theorem homogeneous_projection_step {I : Type*} (L M : HalfPlaneLine) (k ell : Plane →ₗ[ℝ] ℝ)
    (hL : ∀ z, z ∈ L.carrier ↔ k (pointColumn z) = 0)
    (hM : ∀ z, z ∈ M.carrier ↔ ell (pointColumn z) = 0)
    {D : Set ℂ} (hD : D ⊆ ball 0 1) (B : Plane) (U V : I → Plane)
    (hB : B ∈ finiteOver D) (hU : ∀ i, U i ∈ finiteOver D) (hV : ∀ i, V i ∈ finiteOver D)
    (hk : k B ≠ 0) (he : ell B ≠ 0) (hu : ∀ i, k (U i) = 0)
    (hv : ∀ i, centralProjection ell B (U i) = V i)
    (hin : Function.Injective (nativePoint ∘ U)) :
    Nonempty (ProjectionStep L M (nativePoint ∘ U) (nativePoint ∘ V)) := by
  have zero (f : Plane →ₗ[ℝ] ℝ) (v : Plane) (hf : v ∈ finiteOver D) :
      f v = 0 ↔ f (pointColumn (nativePoint v)) = 0 := by
    conv_lhs => rw [finite_column hD hf, map_smul, smul_eq_mul]
    exact mul_eq_zero.trans (or_iff_right hf.1)
  have hoff : nativePoint B ∉ L.carrier := fun h => hk ((zero k B hB).mpr ((hL _).mp h))
  have huL (i) : nativePoint (U i) ∈ L.carrier := (hL _).mpr ((zero k _ (hU i)).mp (hu i))
  have hvM (i) : nativePoint (V i) ∈ M.carrier := by
    apply (hM _).mpr
    apply (zero ell _ (hV i)).mp
    rw [← hv i]
    exact centralProjection_mem_ker ell B _
  refine ⟨⟨nativePoint B, hoff, huL, hvM, hin, ?_, ?_⟩⟩
  · intro i j h
    change nativePoint (V i) = nativePoint (V j) at h
    have hs : (V j) 2 • V i = (V i) 2 • V j := by
      calc
        _ = (V j) 2 • ((V i) 2 • pointColumn (nativePoint (V i))) :=
          congrArg ((V j) 2 • ·) (finite_column hD (hV i))
        _ = (V i) 2 • ((V j) 2 • pointColumn (nativePoint (V j))) := by rw [h, smul_comm]
        _ = _ := congrArg ((V i) 2 • ·) (finite_column hD (hV j)).symm
    have h' : (V j) 2 • U i = (V i) 2 • U j := by
      apply centralProjection_injOn k ell B hk he
      · change k (_ • _) = 0
        rw [map_smul, hu i, smul_zero]
      · change k (_ • _) = 0
        rw [map_smul, hu j, smul_zero]
      · rwa [map_smul, map_smul, hv i, hv j]
    apply hin
    change nativePoint (U i) = nativePoint (U j)
    rw [← nativePoint_smul (U i) (hV j).1, h', nativePoint_smul _ (hV i).1]
  · intro i
    have hne : nativePoint B ≠ nativePoint (U i) := fun h => hoff (h.symm ▸ huL i)
    obtain ⟨Q, hBQ, hUQ⟩ := exists_halfPlaneLine_through _ _ hne
    obtain ⟨P, _, hQ⟩ := exists_kleinLinePlane Q
    have hBp : B ∈ P := by
      rw [finite_column hD hB]
      exact P.smul_mem _ ((hQ _).mp hBQ)
    have hUp : U i ∈ P := by
      rw [finite_column hD (hU i)]
      exact P.smul_mem _ ((hQ _).mp hUQ)
    have hVp : V i ∈ P := by
      rw [← hv i, centralProjection_apply]
      exact P.sub_mem (P.smul_mem _ hUp) (P.smul_mem _ hBp)
    refine ⟨Q, hBQ, hUQ, (hQ _).mpr ?_⟩
    apply (P.smul_mem_iff (hV i).1).mp
    change (V i) 2 • pointColumn (nativePoint (V i)) ∈ P
    rwa [← finite_column hD (hV i)]

theorem projectionStep_branches {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {R' : RiemannSurface Y}
    (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R') (f : X → Y)
    (hf : Function.Injective f) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    {L N M₁ M₂ : HalfPlaneLine} {u v : I → ℍ} (step : ProjectionStep L N u v)
    (c : NativeLineChart M₁) (e : NativeLineChart M₂)
    (h₁ : f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M₁)
    (h₂ : f '' projectedCarrier S.halfPlaneCover N = projectedCarrier T.halfPlaneCover M₂)
    (w z : I → ℍ) (hw : ∀ i, w i ∈ M₁.carrier ∧ T.halfPlaneCover (w i) = f (S.halfPlaneCover (u i)))
    (hz : ∀ i, z i ∈ M₂.carrier ∧ T.halfPlaneCover (z i) = f (S.halfPlaneCover (v i))) :
    ∃ G : Set PGL(2, ℝ), G.Countable ∧ ∀ i, ∃ P ∈ G,
      P • (c.coord (w i) : OnePoint ℝ) = (e.coord (z i) : OnePoint ℝ) := by
  choose C hC using step.connector
  exact projection_countable_branches S T f hf hfull c e h₁ h₂ step.center step.center_off
    u v w z step.input_inj step.output_inj step.input_mem C hC hw hz

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
