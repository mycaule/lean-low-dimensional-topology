module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenVectorCoordinates
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Scalar directional derivatives on the original surface

These are derivatives of ordinary scalar functions along the same native
vector field. The actual chart chain rule identifies their coordinate
expressions, and differentiation of a finite partition makes their sum zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set Filter Topology
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : RiemannSurface X)

/-- The ordinary derivative of a scalar along the given native vector field. -/
def scalarDirectional (P : X → ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → X → ℝ :=
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  fun W x => mvfderiv 𝓘(ℝ, ℂ) P x (W.toFun x)

theorem scalarDirectional_contMDiff (P : X → ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (_ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ P)
      (W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X)),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (scalarDirectional R P W) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro hP W
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp
    ((hP.contMDiff_tangentMap (m := ∞) (by simp)).comp W.contMDiff)

/-- The native scalar derivative has its exact value in every valid original chart. -/
theorem scalarDirectional_eq_chart (e : OriginalComplexChart R) (P : X → ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (_ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ P)
      (W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (x : X) (hx : x ∈ e.val.source),
      scalarDirectional R P W x =
        fderiv ℝ (fun z => P (e.val.symm z)) (e.val x)
          (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (W.toFun x)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro hP W x hx
  let f : ℂ → ℝ := fun z => P (e.val.symm z)
  have hf : DifferentiableAt ℝ f (e.val x) :=
    ((contDiffOn_scalar_in_chart R e hP).contDiffAt
      (e.val.open_target.mem_nhds (e.val.map_source hx))).differentiableAt (by simp)
  have he := mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) e.property hx
  have hnear : f ∘ e.val =ᶠ[𝓝 x] P := by
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    change P (e.val.symm (e.val y)) = P y
    rw [e.val.left_inv hy]
  have hh := congrArg (fun A => A (W.toFun x))
    (hnear.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)))
  rw [mfderiv_comp x hf.mdifferentiableAt he, mfderiv_eq_fderiv] at hh
  exact hh.symm

theorem scalarDirectional_eq_zero_off_tsupport (P : X → ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (x : X), x ∉ tsupport P → scalarDirectional R P W x = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro W x hx
  have hnear : P =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport P).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hh := congrArg (fun A => A (W.toFun x))
    (hnear.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)))
  have hz : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) P x (W.toFun x) = 0 := by
    simpa only [mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply] using hh
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (P x))
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) P x (W.toFun x)) = 0
  rw [hz, map_zero]

/-- The derivatives of any finite smooth partition sum to zero along the same
native vector field, by the ordinary coordinate derivative of its constant sum. -/
theorem sum_scalarDirectional_eq_zero {ι : Type*} (s : Finset ι) (P : ι → X → ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (_ : ∀ i ∈ s, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (P i))
      (_ : ∀ x, ∑ i ∈ s, P i x = 1)
      (W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X)) (x : X),
      ∑ i ∈ s, scalarDirectional R (P i) W x = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro hP hs W x
  let e : OriginalComplexChart R := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hx : x ∈ e.val.source := mem_chart_source ℂ x
  let v := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (W.toFun x)
  have hd (i : ι) (hi : i ∈ s) :
      DifferentiableAt ℝ (fun z => P i (e.val.symm z)) (e.val x) :=
    ((contDiffOn_scalar_in_chart R e (hP i hi)).contDiffAt
      (e.val.open_target.mem_nhds (e.val.map_source hx))).differentiableAt (by simp)
  calc
    (∑ i ∈ s, scalarDirectional R (P i) W x) =
        ∑ i ∈ s, fderiv ℝ (fun z => P i (e.val.symm z)) (e.val x) v := by
      apply Finset.sum_congr rfl
      intro i hi
      exact scalarDirectional_eq_chart R e (P i) (hP i hi) W x hx
    _ = (∑ i ∈ s, fderiv ℝ (fun z => P i (e.val.symm z)) (e.val x)) v :=
      (sum_apply _ _ _).symm
    _ = fderiv ℝ (fun z => ∑ i ∈ s, P i (e.val.symm z)) (e.val x) v := by
      rw [fderiv_fun_sum hd]
    _ = 0 := by
      have heq : (fun z => ∑ i ∈ s, P i (e.val.symm z)) = fun _ : ℂ => (1 : ℝ) :=
        funext fun z => hs (e.val.symm z)
      rw [heq, fderiv_const_apply, zero_apply]

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
