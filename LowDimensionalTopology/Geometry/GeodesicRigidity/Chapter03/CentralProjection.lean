module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Tactic.Module

public section

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

@[expose] def centralProjection (ell : V →ₗ[F] F) (B : V) : V →ₗ[F] V :=
  ell B • LinearMap.id - ell.smulRight B

theorem centralProjection_apply (ell : V →ₗ[F] F) (B u : V) :
    centralProjection ell B u = ell B • u - ell u • B := rfl

theorem centralProjection_mem_ker (ell : V →ₗ[F] F) (B u : V) :
    centralProjection ell B u ∈ LinearMap.ker ell := by
  simp [LinearMap.mem_ker, centralProjection_apply, mul_comm]

theorem centralProjection_reverse (k ell : V →ₗ[F] F) (B u : V) (hu : k u = 0) :
    centralProjection k B (centralProjection ell B u) = (k B * ell B) • u := by
  simp only [centralProjection_apply, map_sub, map_smul, hu]
  module

theorem centralProjection_injOn (k ell : V →ₗ[F] F) (B : V)
    (hk : k B ≠ 0) (hell : ell B ≠ 0) :
    Set.InjOn (centralProjection ell B) (LinearMap.ker k) := by
  intro u hu v hv huv
  apply smul_right_injective V (mul_ne_zero hk hell)
  simpa only [centralProjection_reverse k ell B u hu,
    centralProjection_reverse k ell B v hv] using congrArg (centralProjection k B) huv

def projectionLinearCenter (ell : V →ₗ[F] F) : V →ₗ[F] (V →ₗ[F] V) where
  toFun := centralProjection ell
  map_add' B C := by
    ext u
    simp only [centralProjection_apply, map_add, add_smul, smul_add, LinearMap.add_apply]
    module
  map_smul' c B := by
    ext u
    change centralProjection ell (c • B) u = c • centralProjection ell B u
    rw [centralProjection_apply, centralProjection_apply, ell.map_smul, smul_eq_mul]
    module

def projectionMatrixLinearCenter (ell : (Fin 3 → F) →ₗ[F] F)
    (E : (Fin 2 → F) →ₗ[F] (Fin 3 → F))
    (L : (Fin 3 → F) →ₗ[F] (Fin 2 → F)) :
    (Fin 3 → F) →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun B := LinearMap.toMatrix' (L.comp ((projectionLinearCenter ell B).comp E))
  map_add' B C := by simp [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c B := by simp [map_smul, LinearMap.smul_comp, LinearMap.comp_smul]

theorem projectionMatrixLinearCenter_mulVec (ell : (Fin 3 → F) →ₗ[F] F)
    (E : (Fin 2 → F) →ₗ[F] (Fin 3 → F))
    (L : (Fin 3 → F) →ₗ[F] (Fin 2 → F)) (B : Fin 3 → F) (u : Fin 2 → F) :
    (projectionMatrixLinearCenter ell E L B).mulVec u = L (centralProjection ell B (E u)) := by
  change (LinearMap.toMatrix' (L.comp ((centralProjection ell B).comp E))).mulVec u = _
  exact LinearMap.toMatrix'_mulVec _ _

theorem projectionMatrixLinearCenter_formula (ell : (Fin 3 → F) →ₗ[F] F)
    (E : (Fin 2 → F) →ₗ[F] (Fin 3 → F))
    (L : (Fin 3 → F) →ₗ[F] (Fin 2 → F)) (B : Fin 3 → F) :
    projectionMatrixLinearCenter ell E L B =
      LinearMap.toMatrix' L *
        (ell B • 1 - Matrix.vecMulVec B (fun j => ell (Pi.single j 1))) *
        LinearMap.toMatrix' E := by
  change LinearMap.toMatrix' (L.comp ((centralProjection ell B).comp E)) = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, ← Matrix.mul_assoc]
  congr 2
  simp only [centralProjection, map_sub, map_smul, LinearMap.toMatrix'_id]
  congr 1
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.vecMulVec_apply, mul_comm]

theorem projectionMatrixLinearCenter_det_ne_zero (k ell : (Fin 3 → F) →ₗ[F] F)
    (E : (Fin 2 → F) →ₗ[F] (Fin 3 → F))
    (L : (Fin 3 → F) →ₗ[F] (Fin 2 → F)) (B : Fin 3 → F)
    (hk : k B ≠ 0) (hell : ell B ≠ 0) (hE : Function.Injective E)
    (hEk : ∀ u, k (E u) = 0) (hL : Set.InjOn L (LinearMap.ker ell)) :
    (projectionMatrixLinearCenter ell E L B).det ≠ 0 := by
  have hi : Function.Injective (projectionMatrixLinearCenter ell E L B).mulVec := by
    intro u v huv
    apply hE
    apply centralProjection_injOn k ell B hk hell (hEk u) (hEk v)
    apply hL (centralProjection_mem_ker ell B (E u))
      (centralProjection_mem_ker ell B (E v))
    simpa only [projectionMatrixLinearCenter, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, projectionLinearCenter] using huv
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

end LowDimensionalTopology.Geometry.GeodesicRigidity
