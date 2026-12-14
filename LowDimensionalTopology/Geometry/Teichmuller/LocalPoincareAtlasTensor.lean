/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlasRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.DiscCoverPoincareTensor

/-! The raw analytic hyperbolic-coordinate atlas determines the full
native target metric on both original tangent slots. The tangent identity
is derived from the actual coordinate chain rule and the proved compact
density identification. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic
universe u v
variable {X : Type u} [TopologicalSpace X] {R : RiemannSurface X}

/-- Both tangent slots of an actual local analytic disk coordinate give
its genuine native-chart density tensor. -/
theorem density_tensor (e : OriginalComplexChart R) (H : OpenPartialHomeomorph X ℂ)
    (ha : AnalyticOnNhd ℂ (e.val.symm.trans H) (e.val.symm.trans H).source)
    (x : X) (he : x ∈ e.val.source) (hH : x ∈ H.source)
    (v w : RealSurfaceTangent R x) :
    let := R.toRiemannAtlas.toChartedSpace
    discPoincareTensor (H x)
        (mvfderiv 𝓘(ℝ, ℂ) (H : X → ℂ) x v)
        (mvfderiv 𝓘(ℝ, ℂ) (H : X → ℂ) x w) =
      density e H x * AtlasMetricConstruction.chartForm R e x v w := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let F := e.val.symm.trans H
  have hz : e.val x ∈ F.source := coordinate_mem e H x he hH
  have hdF : DifferentiableAt ℂ F (e.val x) := (ha _ hz).differentiableAt
  have hdR : DifferentiableAt ℝ F (e.val x) := hdF.restrictScalars ℝ
  have heD := mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) e.property he
  have hnear : (H : X → ℂ) =ᶠ[𝓝 x] (F : ℂ → ℂ) ∘ (e.val : X → ℂ) := by
    filter_upwards [e.val.open_source.mem_nhds he] with y hy
    change H y = H (e.val.symm (e.val y))
    rw [e.val.left_inv hy]
  have hval : F (e.val x) = H x := by
    change H (e.val.symm (e.val x)) = H x
    rw [e.val.left_inv he]
  have hComp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      ((F : ℂ → ℂ) ∘ (e.val : X → ℂ)) x := hdR.mdifferentiableAt.comp x heD
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H : X → ℂ) x =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((F : ℂ → ℂ) ∘ (e.val : X → ℂ)) x :=
    (hComp.hasMFDerivAt.congr_of_eventuallyEq_abuse hnear).mfderiv
  have hmv : mvfderiv 𝓘(ℝ, ℂ) (H : X → ℂ) x =
      mvfderiv 𝓘(ℝ, ℂ) ((F : ℂ → ℂ) ∘ (e.val : X → ℂ)) x := by
    unfold mvfderiv
    rw [hmf]
    ext a
    rfl
  have hchain (a : RealSurfaceTangent R x) :
      mvfderiv 𝓘(ℝ, ℂ) (H : X → ℂ) x a =
        fderiv ℝ F (e.val x) (originalChartDifferential R e x a) := by
    rw [hmv]
    calc
      _ = mvfderiv 𝓘(ℝ, ℂ) (F : ℂ → ℂ) (e.val x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.val : X → ℂ) x a) :=
        congrArg (fun L : RealSurfaceTangent R x →L[ℝ] ℂ => L a)
          (mvfderiv_comp x hdR.mdifferentiableAt heD)
      _ = _ := by rw [mvfderiv_eq_fderiv]; rfl
  have hL : IsConformalMap (fderiv ℝ F (e.val x)) :=
    (conformalAt_iff_isConformalMap_fderiv).mp
      (hdF.conformalAt (openPartialHomeomorph_analytic_forward_deriv_ne_zero F ha _ hz))
  have hOne : fderiv ℝ F (e.val x) 1 = deriv F (e.val x) := by
    rw [hdF.fderiv_restrictScalars ℝ]
    rfl
  dsimp only
  rw [discPoincareTensor_apply, poincareDensityDisc_eq_poincareLengthDensity,
    hchain v, hchain w, conformal_inner_eq_norm_apply_one_sq hL, hOne,
    AtlasMetricConstruction.chartForm_apply]
  change poincareLengthDensity (H x) ^ 2 *
      (‖deriv F (e.val x)‖ ^ 2 *
        ⟪originalChartDifferential R e x v, originalChartDifferential R e x w⟫_ℝ) =
    (poincareLengthDensity (F (e.val x)) ^ 2 * ‖deriv F (e.val x)‖ ^ 2) *
      ⟪originalChartDifferential R e x v, originalChartDifferential R e x w⟫_ℝ
  rw [hval]
  ring

/-- The actual raw hyperbolic-coordinate atlas recovers every two-slot
inner product of the same native hyperbolic target model. -/
theorem native_inner_eq_chart_tensor
    (S : ClosedRiemannSurface X) {ι : Type v} (H : ι → OpenPartialHomeomorph X ℂ)
    (hcover : ∀ x : X, ∃ i, x ∈ (H i).source)
    (ha : ∀ i (e : OriginalComplexChart S.toRiemannSurface),
      AnalyticOnNhd ℂ (e.val.symm.trans (H i)) (e.val.symm.trans (H i)).source)
    (hd : ∀ i z, z ∈ (H i).target → ‖z‖ < 1)
    (hoverlap : ∀ i j x, x ∈ (H i).source → x ∈ (H j).source →
      ∃ a c : ℂ, ∃ _hdet : Complex.normSq a - Complex.normSq c = 1,
        (H j : X → ℂ) =ᶠ[𝓝 x] Auxiliary.Analysis.discFractionalMap a c ∘ (H i : X → ℂ))
    (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (i : ι) (x : X) (hi : x ∈ (H i).source)
    (v w : RealSurfaceTangent S.toRiemannSurface x) :
    let := S.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.isRealManifold
    (discCoverAtlasInducedMetric N).metric.inner x v w =
      discPoincareTensor (H i x)
        (mvfderiv 𝓘(ℝ, ℂ) (H i : X → ℂ) x v)
        (mvfderiv 𝓘(ℝ, ℂ) (H i : X → ℂ) x w) := by
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isRealManifold
  let e := chosenNativeChart (R := S.toRiemannSurface) x
  have he : x ∈ e.val.source := (S.cover x).choose_spec.2
  rw [(discCoverAtlasInducedMetric N).inner_eq e x he v w,
    ← density_eq_discCover S H hcover ha hd hoverlap N i e x hi he]
  exact (density_tensor e (H i) (ha i e) x he hi v w).symm

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
