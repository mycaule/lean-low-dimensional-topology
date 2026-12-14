module

public import LowDimensionalTopology.Statements.Teichmuller.OriginalSmoothMetricTensorDivergence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenMatrices

/-!
# Local regularity and native uniqueness of the prescribed divergence

The exact positive-divergence coefficients are smooth on each original chart
for the same arbitrary metric and symmetric tensor. Any two native covectors
satisfying all of those coordinate laws agree. The existence and overlap
compatibility of these local expressions remain a separate prerequisite.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces OriginalMetricGreen
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The literal local coefficient in the original positive-divergence law. -/
def metricTensorDivergenceLocalCoefficient
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (i : Fin 2) (z : ℂ) : ℝ :=
  let μ : ℂ → ℝ := fun w => Real.sqrt (gramMatrix R g e w).det
  (μ z)⁻¹ * (∑ j : Fin 2, fderiv ℝ
    (fun w => μ w * raisedMatrix R g h e w i j) z (Complex.basisOneI j)) -
    (1 / 2 : ℝ) * (∑ k : Fin 2, ∑ l : Fin 2, ∑ j : Fin 2,
      (gramMatrix R g e z)⁻¹ k l * raisedMatrix R g h e z l j *
        fderiv ℝ (fun w => gramMatrix R g e w j k) z (Complex.basisOneI i))

/-- Local smoothness uses only the original metric and tensor, before any
global divergence covector or overlap law has been supplied. -/
theorem metricTensorDivergenceLocalCoefficient_contDiffOn
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) (i : Fin 2) :
    ContDiffOn ℝ ∞ (metricTensorDivergenceLocalCoefficient R g h e i) e.val.target := by
  let μ : ℂ → ℝ := fun z => Real.sqrt (gramMatrix R g e z).det
  have hμ : ContDiffOn ℝ ∞ μ e.val.target :=
    (metricAreaDensity_contDiffOn R.toRiemannSurface g e).congr
      (fun z hz => sqrt_gramMatrix_det R g e z hz)
  have hμinv : ContDiffOn ℝ ∞ (fun z => (μ z)⁻¹) e.val.target :=
    hμ.inv fun z hz => (Real.sqrt_pos.mpr (gramMatrix_det_pos R g e z hz)).ne'
  have hpartial (f : ℂ → ℝ) (hf : ContDiffOn ℝ ∞ f e.val.target) (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (Complex.basisOneI j)) e.val.target :=
    (hf.fderiv_of_isOpen e.val.open_target (m := ∞) (by simp)).clm_apply contDiffOn_const
  unfold metricTensorDivergenceLocalCoefficient
  apply (hμinv.mul (ContDiffOn.sum fun j _ =>
    hpartial _ (hμ.mul (raisedMatrix_contDiffOn R g h e i j)) j)).sub
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro l _
  apply ContDiffOn.sum
  intro j _
  exact ((inverseGramMatrix_contDiffOn R g e k l).mul
    (raisedMatrix_contDiffOn R g h e l j)).mul
      (hpartial _ (gramMatrix_contDiffOn R g e j k) i)

/-- The local coefficient is definitionally the one in the unchanged
original divergence predicate. -/
theorem hasMetricTensorDivergenceCoordinates_iff_localCoefficient
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ delta : ContMDiffSection 𝓘(ℝ, ℂ) (ℂ →L[ℝ] ℝ) ∞
        (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ),
      HasMetricTensorDivergenceCoordinates R g h delta ↔
        ∀ (e : OriginalComplexChart R.toRiemannSurface)
            (z : ℂ) (hz : z ∈ e.val.target) (i : Fin 2),
          delta.toFun (e.val.symm z)
              ((SmoothSurfaceEquiv.originalChartDifferentialEquiv e (e.val.symm z)
                (e.val.map_target hz)).symm (Complex.basisOneI i)) =
            metricTensorDivergenceLocalCoefficient R g h e i z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro delta
  rfl

/-- The full original-coordinate law determines the native covector uniquely,
without assuming existence of a divergence operator. -/
theorem hasMetricTensorDivergenceCoordinates_unique
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ delta eta : ContMDiffSection 𝓘(ℝ, ℂ) (ℂ →L[ℝ] ℝ) ∞
        (fun x : X => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ),
      HasMetricTensorDivergenceCoordinates R g h delta →
      HasMetricTensorDivergenceCoordinates R g h eta → delta = eta := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro delta eta hdelta heta
  apply ContMDiffSection.ext
  intro x
  let e : OriginalComplexChart R.toRiemannSurface :=
    ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hx : x ∈ e.val.source := mem_chart_source ℂ x
  have hz : e.val x ∈ e.val.target := e.val.map_source hx
  let y : X := e.val.symm (e.val x)
  have hy : y ∈ e.val.source := e.val.map_target hz
  have hyx : y = x := e.val.left_inv hx
  let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e y hy
  let B := Complex.basisOneI.map D.symm.toLinearEquiv
  have hlin : (delta.toFun y).toLinearMap = (eta.toFun y).toLinearMap := by
    apply B.ext
    intro i
    change delta.toFun y (D.symm (Complex.basisOneI i)) =
      eta.toFun y (D.symm (Complex.basisOneI i))
    exact (hdelta e (e.val x) hz i).trans (heta e (e.val x) hz i).symm
  have hlinX : (delta.toFun x).toLinearMap = (eta.toFun x).toLinearMap :=
    Eq.mp (congrArg (fun t : X =>
      (delta.toFun t).toLinearMap = (eta.toFun t).toLinearMap) hyx) hlin
  ext v
  exact congrArg (fun A => A v) hlinX

end LowDimensionalTopology.Geometry.Teichmuller
