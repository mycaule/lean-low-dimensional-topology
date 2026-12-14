module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.ProjectiveHessian
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The common affine denominator in `lem:FH-zero-curvature` -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature

local notation "Plane" => Fin 2 → ℝ
local notation "e₀" => (![(1 : ℝ), 0] : Fin 2 → ℝ)
local notation "e₁" => (![0, (1 : ℝ)] : Fin 2 → ℝ)

def affineLift (x : Plane) : Fin 3 → ℝ := ![x 0, x 1, 1]

private theorem affine_of_hessian_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set Plane} {f : Plane → F} (hB : IsOpen B) (hc : IsPreconnected B)
    (hf : ContDiffOn ℝ 2 f B) (hh : B.EqOn (fderiv ℝ (fderiv ℝ f)) 0) :
    ∃ (A : Plane →L[ℝ] F) (c : F), B.EqOn f (fun x => A x + c) := by
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) B := hf.fderiv_of_isOpen hB (by decide)
  obtain ⟨A, hA⟩ := hB.exists_is_const_of_fderiv_eq_zero hc hf'.differentiableOn_one hh
  have hder : B.EqOn (fderiv ℝ f) (fderiv ℝ (fun x => A x)) := by
    intro x hx
    exact (hA x hx).trans A.hasFDerivAt.fderiv.symm
  obtain ⟨c, heq⟩ := hB.exists_eq_add_of_fderiv_eq hc (hf.differentiableOn two_ne_zero)
    A.differentiableOn hder
  exact ⟨A, c, heq⟩

private theorem basis_expansion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Plane →L[ℝ] F) (x : Plane) : A x = x 0 • A e₀ + x 1 • A e₁ := by
  have hx : x = x 0 • e₀ + x 1 • e₁ := by
    funext i
    fin_cases i
    · change x 0 = x 0 * 1 + x 1 * 0
      ring
    · change x 1 = x 0 * 0 + x 1 * 1
      ring
  calc
    A x = A (x 0 • e₀ + x 1 • e₁) := congrArg A hx
    _ = _ := by rw [A.map_add, A.map_smul, A.map_smul]

private def affineMatrix (A : Plane →L[ℝ] Plane) (c : Plane) (D : Plane →L[ℝ] ℝ) (d : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![A e₀ 0, A e₁ 0, c 0; A e₀ 1, A e₁ 1, c 1; D e₀, D e₁, d]

private theorem affineMatrix_mulVec (A : Plane →L[ℝ] Plane) (c : Plane)
    (D : Plane →L[ℝ] ℝ) (d : ℝ) (x : Plane) :
    (affineMatrix A c D d).mulVec (affineLift x) =
      ![(A x + c) 0, (A x + c) 1, D x + d] := by
  rw [basis_expansion A x, basis_expansion D x]
  funext i
  fin_cases i <;> simp [affineMatrix, affineLift, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    smul_eq_mul] <;> ring

private theorem det_affineMatrix (A : Plane →L[ℝ] Plane) (c : Plane) (D : Plane →L[ℝ] ℝ)
    (d : ℝ) (p z : Plane) (t : ℝ) (L : Plane →L[ℝ] Plane)
    (hN : A p + c = t • z) (hD : D p + d = t) (hA : ∀ v, A v = t • L v + D v • z) :
    (affineMatrix A c D d).det = t ^ 3 * det₂ (L e₀) (L e₁) := by
  have hc : c = t • z - A p := eq_sub_iff_add_eq.mpr (by rw [add_comm c, hN])
  have hd : d = t - D p := eq_sub_iff_add_eq.mpr (by rw [add_comm d, hD])
  rw [Matrix.det_fin_three]
  change A e₀ 0 * A e₁ 1 * d - A e₀ 0 * c 1 * D e₁ - A e₁ 0 * A e₀ 1 * d +
    A e₁ 0 * c 1 * D e₀ + c 0 * A e₀ 1 * D e₁ - c 0 * A e₁ 1 * D e₀ = _
  rw [hc, hd, basis_expansion A p, basis_expansion D p, hA e₀, hA e₁]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, det₂]
  ring

theorem exists_projective_matrix_of_zero_hessians {R : Plane → Plane} {den : Plane → ℝ}
    {V B : Set Plane} {p : Plane} (hR : AnalyticOnNhd ℝ R V) (hV : IsPreconnected V)
    (hB : IsOpen B) (hBc : IsPreconnected B) (hBV : B ⊆ V) (hp : p ∈ B)
    (hreg : jacobian R p ≠ 0) (hpos : den p ≠ 0) (hden : ContDiffOn ℝ 2 den B)
    (hHden : B.EqOn (fderiv ℝ (fderiv ℝ den)) 0)
    (hHnum : B.EqOn (fderiv ℝ (fderiv ℝ (fun x => den x • R x))) 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 3) ℝ, ∀ x ∈ V, ∃ t : ℝ, t ≠ 0 ∧
      (M : Matrix (Fin 3) (Fin 3) ℝ).mulVec (affineLift x) = t • affineLift (R x) := by
  obtain ⟨D, d, heqD⟩ := affine_of_hessian_zero hB hBc hden hHden
  have hnum : ContDiffOn ℝ 2 (fun x => den x • R x) B :=
    hden.smul (hR.contDiffOn_of_completeSpace.mono hBV)
  obtain ⟨A, c, heqA⟩ := affine_of_hessian_zero hB hBc hnum hHnum
  have hDp : HasFDerivAt den D p := by
    apply (D.hasFDerivAt.add_const d).congr_of_eventuallyEq
    filter_upwards [hB.mem_nhds hp] with x hx
    exact heqD hx
  have hAp : HasFDerivAt (fun x => den x • R x) A p := by
    apply (A.hasFDerivAt.add_const c).congr_of_eventuallyEq
    filter_upwards [hB.mem_nhds hp] with x hx
    exact heqA hx
  have hA (v : Plane) : A v = den p • fderiv ℝ R p v + D v • R p :=
    congrArg (fun T : Plane →L[ℝ] Plane => T v)
      (hAp.unique (hDp.smul (hR p (hBV hp)).differentiableAt.hasFDerivAt))
  let M := affineMatrix A c D d
  have hM : M.det ≠ 0 := by
    change (affineMatrix A c D d).det ≠ 0
    rw [det_affineMatrix A c D d p (R p) (den p) (fderiv ℝ R p) (heqA hp).symm (heqD hp).symm hA]
    exact mul_ne_zero (pow_ne_zero _ hpos) hreg
  have hscalar : AnalyticOnNhd ℝ (fun x => D x + d) V :=
    fun x _ => (D.analyticAt x).add analyticAt_const
  have haff : AnalyticOnNhd ℝ (fun x => A x + c) V :=
    fun x _ => (A.analyticAt x).add analyticAt_const
  have hnear : (fun x => (D x + d) • R x) =ᶠ[𝓝 p] fun x => A x + c := by
    filter_upwards [hB.mem_nhds hp] with x hx
    have hd : den x = D x + d := heqD hx
    rw [← hd]
    exact heqA hx
  have hall := (hscalar.smul hR).eqOn_of_preconnected_of_eventuallyEq haff hV (hBV hp) hnear
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM, ?_⟩
  intro x hx
  have heq : (D x + d) • R x = A x + c := hall hx
  have hv : M.mulVec (affineLift x) = (D x + d) • affineLift (R x) := by
    rw [show M.mulVec (affineLift x) = _ from affineMatrix_mulVec A c D d x, ← heq]
    funext i
    fin_cases i
    · rfl
    · rfl
    · change D x + d = (D x + d) * 1
      rw [mul_one]
  have hne : D x + d ≠ 0 := by
    intro h
    have hz : M.mulVec (affineLift x) = M.mulVec 0 := by rw [hv, h, zero_smul, Matrix.mulVec_zero]
    have hlast := congrFun (Matrix.mulVec_injective_of_det_ne_zero hM hz) (2 : Fin 3)
    exact one_ne_zero (show (1 : ℝ) = 0 from hlast)
  exact ⟨D x + d, hne, hv⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature
