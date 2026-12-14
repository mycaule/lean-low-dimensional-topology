module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.TwoPencilsForms
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.PencilKernels

/-! # Adapted coordinates for two arbitrary projective pencils -/

@[expose] public section
noncomputable section

open Set Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Envelope Collapse

theorem cross_change_coordinates (T : Matrix (Fin 3) (Fin 3) ℝ) (x y : Column) :
    T.transpose.mulVec (T.mulVec x ⨯₃ T.mulVec y) = T.det • (x ⨯₃ y) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.det_fin_three]
    <;> ring

def transposeGL (T : Matrix3) : Matrix3 :=
  GeneralLinearGroup.mkOfDetNeZero T.val.transpose (by simpa using T.det_ne_zero)

structure PencilNormalForm (N M : Column →ₗ[ℝ] Column) where
  target : Matrix3
  factor : ℝ
  factor_ne : factor ≠ 0
  p : PencilForm
  q : PencilForm
  r : PencilForm
  s : PencilForm
  identity : ∀ x, target.val.mulVec (pencilQuadratic p q r s x) =
    factor • (N x ⨯₃ M x)
  kernel_left : ∀ x, p x = 0 ∧ q x = 0 ↔ N x = 0
  kernel_right : ∀ x, r x = 0 ∧ s x = 0 ↔ M x = 0

def coordinateForm (T : Matrix3) (N : Column →ₗ[ℝ] Column) (i : Fin 3) : PencilForm :=
  (LinearMap.proj i).comp (T.val.mulVecLin.comp N)

theorem pencil_normal_form (N M : Column →ₗ[ℝ] Column) (A B : Column)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : ¬ Proportional A B)
    (hN : ∀ x, N x ⬝ᵥ A = 0) (hM : ∀ x, M x ⬝ᵥ B = 0) :
    Nonempty (PencilNormalForm N M) := by
  have hc := cross_ne_zero hA hB hAB
  have hd : Matrix.det (![A,B,A ⨯₃ B] : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := by
    rw [← triple_product_eq_det, triple_product_permutation A B (A ⨯₃ B),
      triple_product_permutation B (A ⨯₃ B) A]
    exact fun h => hc (dotProduct_self_eq_zero.mp h)
  let T := GeneralLinearGroup.mkOfDetNeZero ![A,B,A ⨯₃ B] hd
  let p := coordinateForm T N 1
  let q := coordinateForm T N 2
  let r := coordinateForm T M 0
  let s := coordinateForm T M 2
  have hn (x : Column) : T.val.mulVec (N x) = ![0,p x,q x] := by
    ext i
    fin_cases i
    · change A ⬝ᵥ N x = 0
      rw [dotProduct_comm]
      exact hN x
    · rfl
    · rfl
  have hm (x : Column) : T.val.mulVec (M x) = ![r x,0,s x] := by
    ext i
    fin_cases i
    · rfl
    · change B ⬝ᵥ M x = 0
      rw [dotProduct_comm]
      exact hM x
    · rfl
  refine ⟨⟨transposeGL T,T.val.det,T.det_ne_zero,p,q,r,s,?_,?_,?_⟩⟩
  · intro x
    have hh := cross_change_coordinates T.val (N x) (M x)
    rw [hn,hm] at hh
    convert hh using 1
    simp [pencilQuadratic, cross_apply, transposeGL]
  · intro x
    constructor
    · rintro ⟨hp,hq⟩
      apply Matrix.mulVec_injective_of_isUnit T.isUnit
      rw [hn,hp,hq]
      simp
    · intro h
      simp [p, q, coordinateForm, h]
  · intro x
    constructor
    · rintro ⟨hr,hs⟩
      apply Matrix.mulVec_injective_of_isUnit T.isUnit
      rw [hm,hr,hs]
      simp
    · intro h
      simp [r, s, coordinateForm, h]

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
