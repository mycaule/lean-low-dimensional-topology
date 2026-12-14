module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveChordCrossRatio
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projectivization.Collinear

@[expose] public section

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Hyperbolic

noncomputable section

private def kleinAffineForm (a : ℂ) (r : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  a.re • LinearMap.proj 0 + a.im • LinearMap.proj 1 - r • LinearMap.proj 2

private theorem kleinAffineForm_column (a x : ℂ) (r : ℝ) :
    kleinAffineForm a r (complexAffineLift x) = inner ℝ a x - r := by
  simp [kleinAffineForm, complexAffineLift, Complex.inner, Complex.mul_re]; ring

theorem exists_kleinLinePlane (L : HalfPlaneLine) :
    ∃ P : Submodule ℝ (Fin 3 → ℝ), Module.finrank ℝ P = 2 ∧
      ∀ z, z ∈ L.carrier ↔ complexAffineLift (halfPlaneKleinCoordinate z) ∈ P := by
  obtain ⟨a, r, ha, hL⟩ := L.klein_affine_equation
  let c := kleinAffineForm a r
  have hc : c ≠ 0 := by
    intro h
    apply ha
    apply Complex.ext
    · simpa [c, kleinAffineForm] using LinearMap.congr_fun h (![1, 0, 0] : Fin 3 → ℝ)
    · simpa [c, kleinAffineForm] using LinearMap.congr_fun h (![0, 1, 0] : Fin 3 → ℝ)
  refine ⟨LinearMap.ker c, ?_, fun z => ?_⟩
  · have h := Module.Dual.finrank_ker_add_one_of_ne_zero hc
    rw [Module.finrank_fin_fun] at h
    omega
  · change z ∈ L.carrier ↔ kleinAffineForm a r (complexAffineLift (halfPlaneKleinCoordinate z)) = 0
    rw [hL, kleinAffineForm_column, sub_eq_zero]

private theorem kleinColumn_ne_zero (z : ℂ) : complexAffineLift z ≠ 0 :=
  fun h => one_ne_zero (congrFun h 2)

private def kleinProjectivePoint (z : ℂ) : Projectivization ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (complexAffineLift z) (kleinColumn_ne_zero z)

private theorem kleinProjectivePoint_injective : Function.Injective kleinProjectivePoint := by
  intro x y h
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _
    (kleinColumn_ne_zero x) (kleinColumn_ne_zero y)).mp h
  have h₂ := congrFun hs (2 : Fin 3)
  change s * 1 = 1 at h₂
  obtain rfl : s = 1 := by simpa only [mul_one] using h₂
  rw [one_smul] at hs
  exact Complex.ext (congrFun hs 0).symm (congrFun hs 1).symm

theorem exists_halfPlaneLine_of_kleinPlane (P : Submodule ℝ (Fin 3 → ℝ))
    (hP : Module.finrank ℝ P = 2) {x y : ℍ} (hxy : x ≠ y)
    (hx : complexAffineLift (halfPlaneKleinCoordinate x) ∈ P)
    (hy : complexAffineLift (halfPlaneKleinCoordinate y) ∈ P) :
    ∃ L : HalfPlaneLine,
      ∀ z, z ∈ L.carrier ↔ complexAffineLift (halfPlaneKleinCoordinate z) ∈ P := by
  obtain ⟨L, hxL, hyL⟩ := exists_halfPlaneLine_through x y hxy
  obtain ⟨Q, hQ, hL⟩ := exists_kleinLinePlane L
  have hne := kleinProjectivePoint_injective.ne (halfPlaneKleinCoordinate_injective.ne hxy)
  have hQP : Q = P := by
    apply Projectivization.line_unique hne Q P hQ hP
    · exact (Submodule.mk_mem_projectivization_iff Q (kleinColumn_ne_zero _)).mpr ((hL x).mp hxL)
    · exact (Submodule.mk_mem_projectivization_iff Q (kleinColumn_ne_zero _)).mpr ((hL y).mp hyL)
    · exact (Submodule.mk_mem_projectivization_iff P (kleinColumn_ne_zero _)).mpr hx
    · exact (Submodule.mk_mem_projectivization_iff P (kleinColumn_ne_zero _)).mpr hy
  exact ⟨L, hQP ▸ hL⟩

def mappedKleinPlane (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (P : Submodule ℝ (Fin 3 → ℝ)) : Submodule ℝ (Fin 3 → ℝ) := P.map A.val.mulVecLin

theorem finrank_mappedKleinPlane (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (P : Submodule ℝ (Fin 3 → ℝ)) : Module.finrank ℝ (mappedKleinPlane A P) =
      Module.finrank ℝ P :=
  (Submodule.equivMapOfInjective A.val.mulVecLin
    (Matrix.mulVec_injective_of_isUnit A.isUnit) P).finrank_eq.symm

theorem image_mem_mappedKleinPlane (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (P : Submodule ℝ (Fin 3 → ℝ)) {z : ℂ} (hz : complexAffineLift z ∈ P)
    (hd : projectiveAffineDenominator A.val z ≠ 0) :
    complexAffineLift (projectiveAffineImage A.val z) ∈ mappedKleinPlane A P := by
  have h : A.val.mulVec (complexAffineLift z) ∈ mappedKleinPlane A P := ⟨_, hz, rfl⟩
  rw [mulVec_complexAffineLift A.val z hd] at h
  exact ((mappedKleinPlane A P).smul_mem_iff hd).mp h

end

end LowDimensionalTopology.Geometry.GeodesicRigidity
