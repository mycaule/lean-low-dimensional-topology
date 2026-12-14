module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenPlane
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenLocalization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalTensorL2Integrability

/-!
# The actual Gram and raised matrices in the original Green identity

The coefficient matrix in the existing divergence contract is the transpose
of the actual raised endomorphism matrix. It equals `H * G⁻¹`; the full tensor
contraction consequently uses the symmetric matrix `G⁻¹ * H * G⁻¹`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

def gramMatrix (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => metricGramInChart g e (e.val.symm z) (Complex.basisOneI i) (Complex.basisOneI j)

def tensorMatrix (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => symmetricTensorGramInChart R h e (e.val.symm z)
    (Complex.basisOneI i) (Complex.basisOneI j)

open scoped Classical in
def raisedMatrix (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  fun i j => if hz : z ∈ e.val.target then
    let x := e.val.symm z
    let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x (e.val.map_target hz)
    Complex.basisOneI.repr (D (metricRaisedTensor R g h x (D.symm (Complex.basisOneI i)))) j
  else 0

theorem gramMatrix_isSymm (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target) :
    (gramMatrix R g e z).IsSymm := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  apply Matrix.IsSymm.ext
  intro i j
  simp only [gramMatrix, metricGramInChart_eq g e _ (e.val.map_target hz)]
  exact g.symm _ _ _

theorem tensorMatrix_isSymm (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target) :
    (tensorMatrix R h e z).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [tensorMatrix, symmetricTensorGramInChart_eq R h e _ (e.val.map_target hz)]
  exact h.property _ _ _

theorem gramMatrix_det (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target) :
    (gramMatrix R g e z).det =
      let B := metricGramInChart g e (e.val.symm z)
      B 1 1 * B Complex.I Complex.I - (B 1 Complex.I) ^ 2 := by
  have hs := (gramMatrix_isSymm R g e z hz).apply 0 1
  rw [Matrix.det_fin_two, hs]
  simp only [gramMatrix, Complex.coe_basisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_two]

theorem gramMatrix_det_pos (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target) :
    0 < (gramMatrix R g e z).det := by
  rw [gramMatrix_det R g e z hz, metricGramInChart_eq g e _ (e.val.map_target hz)]
  exact (metricGram_positive g e _ (e.val.map_target hz)).2.2

theorem sqrt_gramMatrix_det (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target) :
    Real.sqrt (gramMatrix R g e z).det = metricAreaDensity g e z := by
  rw [gramMatrix_det R g e z hz]
  rfl

/-- The coefficient in the old divergence formula is the actual tensor matrix
times the inverse of the same original Gram matrix. -/
theorem raisedMatrix_eq (g : SmoothSurfaceMetric R.toRiemannSurface)
    (h : SmoothSymmetricTwoTensor R) (e : OriginalComplexChart R.toRiemannSurface)
    (z : ℂ) (hz : z ∈ e.val.target) :
    raisedMatrix R g h e z = tensorMatrix R h e z * (gramMatrix R g e z)⁻¹ := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let x := e.val.symm z
  have hx : x ∈ e.val.source := e.val.map_target hz
  let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx
  let B := Complex.basisOneI.map D.symm.toLinearEquiv
  let G := gramMatrix R g e z
  let H := tensorMatrix R h e z
  have hG : LinearMap.BilinForm.toMatrix B (g.inner x).toLinearMap₁₂ = G := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change g.inner x (D.symm (Complex.basisOneI i)) (D.symm (Complex.basisOneI j)) =
      metricGramInChart g e x (Complex.basisOneI i) (Complex.basisOneI j)
    simp only [metricGramInChart_eq g e x hx, metricGramForm,
      ContinuousLinearMap.bilinearComp_apply, D, ContinuousLinearEquiv.coe_coe]
  have hH : LinearMap.BilinForm.toMatrix B (h.val.toFun x).toLinearMap₁₂ = H := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change h.val.toFun x (D.symm (Complex.basisOneI i)) (D.symm (Complex.basisOneI j)) =
      symmetricTensorGramInChart R h e x (Complex.basisOneI i) (Complex.basisOneI j)
    simp only [symmetricTensorGramInChart_eq R h e x hx, symmetricTensorGramForm,
      ContinuousLinearMap.bilinearComp_apply, D, ContinuousLinearEquiv.coe_coe]
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (gramMatrix_det_pos R g e z hz).ne'
  have hmat : LinearMap.toMatrix B B (metricRaisedTensor R g h x) = G⁻¹ * H := by
    have heq : LinearMap.BilinForm.compRight (g.inner x).toLinearMap₁₂
        (metricRaisedTensor R g h x) = (h.val.toFun x).toLinearMap₁₂ := by
      ext v w
      change g.inner x v (metricRaisedTensor R g h x w) = h.val.toFun x v w
      rw [g.symm x v (metricRaisedTensor R g h x w), metricRaisedTensor_spec]
      exact h.property x w v
    have hm := congrArg (LinearMap.BilinForm.toMatrix B) heq
    rw [LinearMap.BilinForm.toMatrix_compRight, hG, hH] at hm
    calc
      LinearMap.toMatrix B B (metricRaisedTensor R g h x) =
          G⁻¹ * (G * LinearMap.toMatrix B B (metricRaisedTensor R g h x)) :=
        (Matrix.nonsing_inv_mul_cancel_left G _ hdet).symm
      _ = G⁻¹ * H := by rw [hm]
  have htranspose : raisedMatrix R g h e z =
      Matrix.transpose (LinearMap.toMatrix B B (metricRaisedTensor R g h x)) := by
    ext i j
    simp only [raisedMatrix, dite_eq_left hz, Matrix.transpose_apply, LinearMap.toMatrix_apply]
    rfl
  rw [htranspose, hmat, Matrix.transpose_mul, (tensorMatrix_isSymm R h e z hz).eq,
    (gramMatrix_isSymm R g e z hz).inv.eq]

/-- The symmetric twice-raised matrix gives the exact original tensor contraction. -/
theorem pointwisePairing_eq_trace (g : SmoothSurfaceMetric R.toRiemannSurface)
    (h k : SmoothSymmetricTwoTensor R) (e : OriginalComplexChart R.toRiemannSurface)
    (z : ℂ) (hz : z ∈ e.val.target) :
    metricTensorPointwisePairing R g h k (e.val.symm z) =
      Matrix.trace (((gramMatrix R g e z)⁻¹ * tensorMatrix R h e z *
        (gramMatrix R g e z)⁻¹) * tensorMatrix R k e z) := by
  have hp := metricTensorPointwisePairing_matrix_in_original_chart R g h k e _
    (e.val.map_target hz)
  change metricTensorPointwisePairing R g h k (e.val.symm z) =
    Matrix.trace (((gramMatrix R g e z)⁻¹ * tensorMatrix R h e z) *
      ((gramMatrix R g e z)⁻¹ * tensorMatrix R k e z)) at hp
  simpa only [Matrix.mul_assoc] using hp

theorem gramMatrix_contDiffOn (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => gramMatrix R g e z i j) e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  have hB := ((metricGramInChart_contMDiffOn g e).comp
    (contMDiffOn_symm_of_mem_maximalAtlas he)
    (fun z hz => e.val.map_target hz)).contDiffOn
  exact (hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem tensorMatrix_contDiffOn (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => tensorMatrix R h e z i j) e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  have hB := ((symmetricTensorGramInChart_contMDiffOn R h e).comp
    (contMDiffOn_symm_of_mem_maximalAtlas he)
    (fun z hz => e.val.map_target hz)).contDiffOn
  exact (hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem inverseGramMatrix_contDiffOn (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => (gramMatrix R g e z)⁻¹ i j) e.val.target := by
  classical
  have hG := gramMatrix_contDiffOn R g e
  have hdet : ContDiffOn ℝ ∞ (fun z => (gramMatrix R g e z).det) e.val.target := by
    simp_rw [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun k _ => hG (σ k) k)
  have hadj : ContDiffOn ℝ ∞
      (fun z => (gramMatrix R g e z).adjugate i j) e.val.target := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro k _
    by_cases hk : σ k = j
    · simp only [Matrix.updateRow_apply, hk]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_apply, ite_eq_right hk]
      exact hG (σ k) k
  have hinv : ContDiffOn ℝ ∞ (fun z => (gramMatrix R g e z).det⁻¹) e.val.target :=
    hdet.inv fun z hz => (gramMatrix_det_pos R g e z hz).ne'
  apply (hinv.mul hadj).congr
  intro z _
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]

theorem raisedMatrix_contDiffOn (g : SmoothSurfaceMetric R.toRiemannSurface)
    (h : SmoothSymmetricTwoTensor R) (e : OriginalComplexChart R.toRiemannSurface)
    (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z => raisedMatrix R g h e z i j) e.val.target := by
  have hm : ContDiffOn ℝ ∞
      (fun z => (tensorMatrix R h e z * (gramMatrix R g e z)⁻¹) i j) e.val.target := by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ =>
      (tensorMatrix_contDiffOn R h e i k).mul (inverseGramMatrix_contDiffOn R g e k j)
  exact hm.congr fun z hz => congrArg (fun M => M i j) (raisedMatrix_eq R g h e z hz)

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
