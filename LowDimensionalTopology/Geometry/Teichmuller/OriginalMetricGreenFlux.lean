module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenMatrices
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenDirectional
public import Mathlib.Tactic.FinCases

/-!
# The full original-metric coordinate flux

The existing Lie and positive-divergence coordinate laws combine by the
ordinary product rule. All matrix entries and derivatives are those of the
same original metric and the same given native tensor and vector field.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

open scoped Classical in
def vectorCoefficient (R : RiemannSurface X) (e : OriginalComplexChart R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → ℂ → Fin 2 → ℝ :=
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  fun V z i => if hz : z ∈ e.val.target then
    Complex.basisOneI.repr
      (SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm z)
        (e.val.map_target hz) (V.toFun (e.val.symm z))) i else 0

theorem vectorCoefficient_eq (R : RiemannSurface X) (e : OriginalComplexChart R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X)) (z : ℂ) (i : Fin 2),
      vectorCoefficient R e V z i = Complex.basisOneI.repr (vectorCoordinates R e V z) i := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V z i
  by_cases hz : z ∈ e.val.target
  · simp only [vectorCoefficient, vectorCoordinates, dite_eq_left hz]
  · simp only [vectorCoefficient, vectorCoordinates, dite_eq_right hz, map_zero,
      Finsupp.zero_apply]

theorem vectorCoefficient_contDiffOn (R : RiemannSurface X) (e : OriginalComplexChart R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X)) (i : Fin 2),
      ContDiffOn ℝ ∞ (fun z => vectorCoefficient R e V z i) e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V i
  simp only [vectorCoefficient_eq]
  fin_cases i
  · exact Complex.reCLM.contDiff.comp_contDiffOn (vectorCoordinates_contDiffOn R e V)
  · exact Complex.imCLM.contDiff.comp_contDiffOn (vectorCoordinates_contDiffOn R e V)

theorem vector_expansion (R : RiemannSurface X) (e : OriginalComplexChart R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (z : ℂ) (hz : z ∈ e.val.target),
      let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm z)
        (e.val.map_target hz)
      V.toFun (e.val.symm z) =
        ∑ i : Fin 2, vectorCoefficient R e V z i • D.symm (Complex.basisOneI i) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V z hz
  let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm z)
    (e.val.map_target hz)
  have he := congrArg D.symm (Complex.basisOneI.sum_repr (D (V.toFun (e.val.symm z))))
  simp only [map_sum, map_smul, D.symm_apply_apply] at he
  simpa only [vectorCoefficient, dite_eq_left hz, D] using he.symm

theorem raised_vectorCoefficient (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (_ : ∀ x, W.toFun x = metricRaisedTensor R g h x (V.toFun x))
      (z : ℂ) (_ : z ∈ e.val.target) (j : Fin 2),
      vectorCoefficient R.toRiemannSurface e W z j =
        ∑ i : Fin 2, raisedMatrix R g h e z i j *
          vectorCoefficient R.toRiemannSurface e V z i := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V W hW z hz j
  let x := e.val.symm z
  let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x (e.val.map_target hz)
  let a : RealSurfaceTangent R.toRiemannSurface x →ₗ[ℝ] ℝ :=
    (Complex.basisOneI.coord j).comp
      (D.toLinearEquiv.toLinearMap.comp (metricRaisedTensor R g h x))
  have hv : V.toFun x = ∑ i : Fin 2,
      vectorCoefficient R.toRiemannSurface e V z i • D.symm (Complex.basisOneI i) :=
    vector_expansion R.toRiemannSurface e V z hz
  have ha := congrArg a hv
  simp only [map_sum, map_smul, smul_eq_mul] at ha
  have hvalue : vectorCoefficient R.toRiemannSurface e W z j = a (V.toFun x) := by
    simp only [vectorCoefficient, dite_eq_left hz]
    change Complex.basisOneI.repr (D (W.toFun x)) j = a (V.toFun x)
    rw [hW x]
    rfl
  have hb (i : Fin 2) : a (D.symm (Complex.basisOneI i)) = raisedMatrix R g h e z i j := by
    simp only [raisedMatrix, dite_eq_left hz]
    rfl
  rw [hvalue, ha]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb]
  exact mul_comm _ _

theorem scalarDirectional_eq_coordinate_sum (R : RiemannSurface X)
    (e : OriginalComplexChart R) (P : X → ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (_ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ P)
      (W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (z : ℂ) (_ : z ∈ e.val.target),
      scalarDirectional R P W (e.val.symm z) =
        ∑ j : Fin 2, vectorCoefficient R e W z j *
          fderiv ℝ (fun w => P (e.val.symm w)) z (Complex.basisOneI j) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro hP W z hz
  have hd := scalarDirectional_eq_chart R e P hP W (e.val.symm z) (e.val.map_target hz)
  rw [e.val.right_inv hz] at hd
  rw [hd]
  let v := SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm z)
    (e.val.map_target hz) (W.toFun (e.val.symm z))
  change fderiv ℝ (fun w => P (e.val.symm w)) z v = _
  rw [← Complex.basisOneI.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, vectorCoefficient, dite_eq_left hz]
  rfl

variable (R : ClosedRiemannSurface X)

def greenScalar (g : SmoothSurfaceMetric R.toRiemannSurface)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u}) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) →
      SmoothSymmetricTwoTensor R → SmoothSymmetricTwoTensor R → X → ℝ :=
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  fun V L h x => metricTensorPointwisePairing R g h L x +
    2 * (metricTensorDivergence R g hdiv h).toFun x (V.toFun x)

theorem greenScalar_continuous (g : SmoothSurfaceMetric R.toRiemannSurface)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u}) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (L h : SmoothSymmetricTwoTensor R), Continuous (greenScalar R g hdiv V L h) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V L h
  exact (continuous_metricTensorPointwisePairing R g h L).add
    (continuous_const.mul
      (contMDiff_original_covector_vectorField_apply R
        (metricTensorDivergence R g hdiv h) V).continuous)

/-- The literal local divergence coefficients give twice the weighted flux,
using only the actual Lie coordinate law and the same raised vector field. -/
theorem localCoefficient_coordinate_flux (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (L h : SmoothSymmetricTwoTensor R)
      (_ : HasOriginalMetricLieCoordinates R g V L)
      (_ : ∀ x, W.toFun x = metricRaisedTensor R g h x (V.toFun x))
      (z : ℂ) (_ : z ∈ e.val.target),
      let μ : ℂ → ℝ := fun w => Real.sqrt (gramMatrix R g e w).det
      μ z * (metricTensorPointwisePairing R g h L (e.val.symm z) +
        2 * ∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h e i z *
          vectorCoefficient R.toRiemannSurface e V z i) =
        2 * ∑ j : Fin 2, fderiv ℝ
          (fun w => μ w * vectorCoefficient R.toRiemannSurface e W w j) z
          (Complex.basisOneI j) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V W L h hL hW z hz
  let b : Fin 2 → ℂ := Complex.basisOneI
  let G := gramMatrix R g e
  let H := tensorMatrix R h e
  let A := raisedMatrix R g h e
  let C := vectorCoefficient R.toRiemannSurface e V
  let μ : ℂ → ℝ := fun w => Real.sqrt (G w).det
  let Q := (G z)⁻¹ * H z * (G z)⁻¹
  let dG : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k i j => fderiv ℝ (fun w => G w i j) z (b k)
  let dC : Matrix (Fin 2) (Fin 2) ℝ := fun j i => fderiv ℝ (fun w => C w i) z (b j)
  let x := e.val.symm z
  let δ : Fin 2 → ℝ := fun i => metricTensorDivergenceLocalCoefficient R g h e i z
  let T : Fin 2 → ℝ := fun i =>
    ∑ k : Fin 2, ∑ l : Fin 2, ∑ j : Fin 2, (G z)⁻¹ k l * A z l j * dG i j k
  have hGsym : (G z).IsSymm := gramMatrix_isSymm R g e z hz
  have hHsym : (H z).IsSymm := tensorMatrix_isSymm R h e z hz
  have hA : A z = H z * (G z)⁻¹ := raisedMatrix_eq R g h e z hz
  have hQsym : Q.IsSymm := by
    change Matrix.transpose Q = Q
    simp only [Q, Matrix.transpose_mul, hGsym.inv.eq, hHsym.eq, Matrix.mul_assoc]
  have hGQ : G z * Q = A z := by
    calc
      G z * Q = (G z * ((G z)⁻¹ * H z)) * (G z)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = H z * (G z)⁻¹ := by
        rw [Matrix.mul_nonsing_inv_cancel_left _ _
          (isUnit_iff_ne_zero.mpr (gramMatrix_det_pos R g e z hz).ne')]
      _ = A z := hA.symm
  have hQT (i : Fin 2) : Matrix.trace (Q * dG i) = T i := by
    have hQ : Q = (G z)⁻¹ * A z := by rw [hA, ← Matrix.mul_assoc]
    rw [hQ]
    simp only [T, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hLie : tensorMatrix R L e z = fun i j =>
      ∑ k : Fin 2, (C z k * dG k i j + G z i k * dC j k + G z j k * dC i k) := by
    ext i j
    change symmetricTensorGramInChart R L e x (b i) (b j) = _
    rw [symmetricTensorGramInChart_eq R L e x (e.val.map_target hz)]
    exact hL e z hz i j
  have hp : metricTensorPointwisePairing R g h L x =
      (∑ i : Fin 2, C z i * T i) + 2 * ∑ i : Fin 2, ∑ j : Fin 2, A z i j * dC j i := by
    rw [pointwisePairing_eq_trace R g h L e z hz, hLie]
    have ht := trace_metricLie_matrix (G z) Q (C z) dG dC
      (hGsym.apply 0 1) (hQsym.apply 0 1)
    simpa only [hGQ, hQT] using ht
  have hδ (i : Fin 2) : δ i = (μ z)⁻¹ *
      (∑ j : Fin 2, fderiv ℝ (fun w => μ w * A w i j) z (b j)) - (1 / 2 : ℝ) * T i :=
    rfl
  have hμ : ContDiffOn ℝ ∞ μ e.val.target :=
    (metricAreaDensity_contDiffOn R.toRiemannSurface g e).congr
      fun w hw => sqrt_gramMatrix_det R g e w hw
  have hμA (i j : Fin 2) : DifferentiableAt ℝ (fun w => μ w * A w i j) z :=
    ((hμ.mul (raisedMatrix_contDiffOn R g h e i j)).contDiffAt
      (e.val.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hC (i : Fin 2) : DifferentiableAt ℝ (fun w => C w i) z :=
    ((vectorCoefficient_contDiffOn R.toRiemannSurface e V i).contDiffAt
      (e.val.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hflux (j : Fin 2) :
      fderiv ℝ (fun w => μ w * vectorCoefficient R.toRiemannSurface e W w j) z (b j) =
        ∑ i : Fin 2, (C z i * fderiv ℝ (fun w => μ w * A w i j) z (b j) +
          μ z * A z i j * dC j i) := by
    have hnear : (fun w => μ w * vectorCoefficient R.toRiemannSurface e W w j) =ᶠ[𝓝 z]
        (fun w => ∑ i : Fin 2, (μ w * A w i j) * C w i) := by
      filter_upwards [e.val.open_target.mem_nhds hz] with w hw
      rw [raised_vectorCoefficient R g h e V W hW w hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    have hprod (i : Fin 2) : HasFDerivAt (fun w => (μ w * A w i j) * C w i)
        ((μ z * A z i j) • fderiv ℝ (fun w => C w i) z +
          C z i • fderiv ℝ (fun w => μ w * A w i j) z) z :=
      (hμA i j).hasFDerivAt.mul (hC i).hasFDerivAt
    have hsum : HasFDerivAt (fun w => ∑ i : Fin 2, (μ w * A w i j) * C w i)
        (∑ i : Fin 2, ((μ z * A z i j) • fderiv ℝ (fun w => C w i) z +
          C z i • fderiv ℝ (fun w => μ w * A w i j) z)) z :=
      HasFDerivAt.fun_sum fun i _ => hprod i
    rw [hnear.fderiv_eq, hsum.fderiv, sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact add_comm _ _
  have halg := weighted_green_algebra (μ z) (metricTensorPointwisePairing R g h L x)
    (A z) dC (fun i j => fderiv ℝ (fun w => μ w * A w i j) z (b j))
    (C z) δ T (Real.sqrt_pos.mpr (gramMatrix_det_pos R g e z hz)).ne' hp hδ
  change μ z * (metricTensorPointwisePairing R g h L x +
    2 * ∑ i : Fin 2, δ i * C z i) =
    2 * ∑ j : Fin 2, fderiv ℝ
      (fun w => μ w * vectorCoefficient R.toRiemannSurface e W w j) z (b j)
  rw [halg, Finset.sum_comm]
  apply congrArg (fun t : ℝ => 2 * t)
  exact Finset.sum_congr rfl fun j _ => (hflux j).symm

/-- The prescribed coordinate laws give exactly twice the weighted flux
divergence, with the positive-divergence sign fixed by the original contract. -/
theorem greenScalar_coordinate_flux (g : SmoothSurfaceMetric R.toRiemannSurface)
    (hdiv : Unproved.Teichmuller.OriginalSmoothMetricTensorDivergence.{u})
    (e : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (L h : SmoothSymmetricTwoTensor R)
      (_ : HasOriginalMetricLieCoordinates R g V L)
      (_ : ∀ x, W.toFun x = metricRaisedTensor R g h x (V.toFun x))
      (z : ℂ) (_ : z ∈ e.val.target),
      let μ : ℂ → ℝ := fun w => Real.sqrt (gramMatrix R g e w).det
      μ z * greenScalar R g hdiv V L h (e.val.symm z) =
        2 * ∑ j : Fin 2, fderiv ℝ
          (fun w => μ w * vectorCoefficient R.toRiemannSurface e W w j) z
          (Complex.basisOneI j) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V W L h hL hW z hz
  have hδV : (metricTensorDivergence R g hdiv h).toFun (e.val.symm z)
      (V.toFun (e.val.symm z)) =
      ∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h e i z *
        vectorCoefficient R.toRiemannSurface e V z i := by
    rw [vector_expansion R.toRiemannSurface e V z hz]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [metricTensorDivergence_coordinates R g hdiv h e z hz i]
    exact mul_comm _ _
  have hflux := localCoefficient_coordinate_flux R g e V W L h hL hW z hz
  simpa only [greenScalar, hδV] using hflux

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
