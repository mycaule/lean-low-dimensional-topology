module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricDivergenceLocal
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The local positive divergence of the same original metric

The derivative of the positive Gram density is half the inverse-Gram
contraction of the Gram derivative. Consequently the prescribed local
divergence of the metric itself is zero, without any global divergence input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces OriginalMetricGreen
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- Raising the given metric by itself is the identity on the original fibre. -/
theorem metricRaisedTensor_metric (g : SmoothSurfaceMetric R.toRiemannSurface)
    (x : X) (v : RealSurfaceTangent R.toRiemannSurface x) :
    metricRaisedTensor R g g.toSymmetricTwoTensor x v = v := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  apply sub_eq_zero.mp
  apply (metricForm_nondegenerate R g x).1
  intro w
  change g.inner x (metricRaisedTensor R g g.toSymmetricTwoTensor x v - v) w = 0
  rw [map_sub, sub_apply, metricRaisedTensor_spec]
  exact sub_self _

/-- The actual raised matrix of the metric is the identity in every chart. -/
theorem raisedMatrix_metric (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target) :
    raisedMatrix R g g.toSymmetricTwoTensor e z = 1 := by
  classical
  ext i j
  simp only [raisedMatrix, dite_eq_left hz, metricRaisedTensor_metric,
    ContinuousLinearEquiv.apply_symm_apply, Module.Basis.repr_self_apply,
    Matrix.one_apply]

/-- The logarithmic derivative of the positive Gram density uses the full
inverse Gram matrix of the same arbitrary original metric. -/
theorem gramDensity_log_derivative (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ) (hz : z ∈ e.val.target) (v : ℂ) :
    let G := gramMatrix R g e
    let μ : ℂ → ℝ := fun w => Real.sqrt (G w).det
    (μ z)⁻¹ * fderiv ℝ μ z v =
      (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ l : Fin 2,
        (G z)⁻¹ k l * fderiv ℝ (fun w => G w l k) z v := by
  let G := gramMatrix R g e
  let μ : ℂ → ℝ := fun w => Real.sqrt (G w).det
  let dG : Fin 2 → Fin 2 → ℂ →L[ℝ] ℝ :=
    fun i j => fderiv ℝ (fun w => G w i j) z
  have hG (i j : Fin 2) : HasFDerivAt (fun w => G w i j) (dG i j) z :=
    (((gramMatrix_contDiffOn R g e i j).contDiffAt
      (e.val.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun w => (G w).det)
      (G z 0 0 • dG 1 1 + G z 1 1 • dG 0 0 -
        (G z 0 1 • dG 1 0 + G z 1 0 • dG 0 1)) z := by
    simpa only [Matrix.det_fin_two] using
      ((hG 0 0).fun_mul (hG 1 1)).fun_sub ((hG 0 1).fun_mul (hG 1 0))
  have hdet : 0 < (G z).det := gramMatrix_det_pos R g e z hz
  have hsq : (μ z) ^ 2 = (G z).det := Real.sq_sqrt hdet.le
  have hfactor : (μ z)⁻¹ * (1 / (2 * μ z)) = (1 / 2 : ℝ) * (G z).det⁻¹ := by
    rw [← hsq]
    simp only [one_div, mul_inv_rev, pow_two]
    ring
  have htrace :
      (∑ k : Fin 2, ∑ l : Fin 2, (G z)⁻¹ k l * dG l k v) =
        (G z).det⁻¹ * (G z 0 0 * dG 1 1 v + G z 1 1 * dG 0 0 v -
          (G z 0 1 * dG 1 0 v + G z 1 0 * dG 0 1 v)) := by
    simp only [Fin.sum_univ_two, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  change (μ z)⁻¹ * fderiv ℝ μ z v = (1 / 2 : ℝ) *
    ∑ k : Fin 2, ∑ l : Fin 2, (G z)⁻¹ k l * dG l k v
  rw [(hd.sqrt hdet.ne').fderiv, smul_apply, smul_eq_mul, htrace]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [← mul_assoc, hfactor]
  ring

/-- The literal positive-divergence formula annihilates the same original
metric, before any covector has been glued across charts. -/
theorem metricTensorDivergenceLocalCoefficient_metric
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (i : Fin 2)
    (z : ℂ) (hz : z ∈ e.val.target) :
    metricTensorDivergenceLocalCoefficient R g g.toSymmetricTwoTensor e i z = 0 := by
  let G := gramMatrix R g e
  let μ : ℂ → ℝ := fun w => Real.sqrt (G w).det
  have hpartial (j : Fin 2) :
      fderiv ℝ (fun w => μ w * raisedMatrix R g g.toSymmetricTwoTensor e w i j) z =
        if i = j then fderiv ℝ μ z else 0 := by
    have hnear : (fun w => μ w * raisedMatrix R g g.toSymmetricTwoTensor e w i j) =ᶠ[𝓝 z]
        (fun w => μ w * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
      filter_upwards [e.val.open_target.mem_nhds hz] with w hw
      rw [raisedMatrix_metric R g e w hw]
    rw [hnear.fderiv_eq]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hsum :
      (∑ j : Fin 2, fderiv ℝ
        (fun w => μ w * raisedMatrix R g g.toSymmetricTwoTensor e w i j) z
        (Complex.basisOneI j)) = fderiv ℝ μ z (Complex.basisOneI i) := by
    calc
      _ = ∑ j : Fin 2, if i = j then fderiv ℝ μ z (Complex.basisOneI j) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hpartial j]
        split_ifs <;> rfl
      _ = _ := by simp
  have hlog := gramDensity_log_derivative R g e z hz (Complex.basisOneI i)
  change (μ z)⁻¹ * _ - (1 / 2 : ℝ) * _ = 0
  rw [hsum, raisedMatrix_metric R g e z hz]
  change (μ z)⁻¹ * fderiv ℝ μ z (Complex.basisOneI i) = _ at hlog
  simp [Fin.sum_univ_two, Matrix.one_apply] at hlog ⊢
  linarith only [hlog]

end LowDimensionalTopology.Geometry.Teichmuller
