module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodBeltramiDerivative
public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.NormalizedTorusDzDescent

/-!
# The original Beltrami coefficient on the actual covering plane

The norm of cover evaluation is the intrinsic norm of the original tensor.
For a differentiable lift, conformal covering coordinates identify this value
with the actual plane dilatation. The charts are the original surface charts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology Module
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- Cover evaluation has the intrinsic coefficient norm at the original point. -/
theorem norm_torusCoverBeltramiValue (τ : ℍ)
    (μ : BeltramiDifferential (normalizedTorusModel τ).surface.toRiemannAtlas) (z : ℂ) :
    ‖torusCoverBeltramiValue τ μ z‖ = μ.abs ((normalizedTorusModel τ).projection z) := by
  let A := (normalizedTorusModel τ).surface.toRiemannAtlas
  let p := (normalizedTorusModel τ).projection
  let c := A.cover (p z)
  let e : BeltramiDifferential.Chart A := ⟨c.choose, c.choose_spec.1⟩
  have he : p z ∈ e.val.source := c.choose_spec.2
  have hd := normalizedTorusCoverChart_deriv_ne_zero τ e z he
  change ‖μ.coeff e ⟨e.val (p z), e.val.map_source he⟩ *
    conj (deriv (e.val ∘ p) z) / deriv (e.val ∘ p) z‖ = μ.abs (p z)
  rw [norm_div, norm_mul, Complex.norm_conj,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hd), μ.abs_eq_coeff e (p z) he]

/-- The cover coefficient is bounded by the actual uniform tensor norm. -/
theorem norm_torusCoverBeltramiValue_toTensor_le (τ : ℍ)
    (μ : BeltramiDifferential.BanachSpace (normalizedClosedTorus τ).toRiemannAtlas) (z : ℂ) :
    ‖torusCoverBeltramiValue τ (BeltramiDifferential.toTensor μ) z‖ ≤ ‖μ‖ := by
  rw [norm_torusCoverBeltramiValue, ← BeltramiDifferential.norm_toTensor μ]
  exact (BeltramiDifferential.toTensor μ).abs_le_supNorm _

/-- Differences of original tensor coefficients pull back literally. -/
theorem torusCoverBeltramiValue_sub (τ : ℍ)
    (μ ν : BeltramiDifferential (normalizedTorusModel τ).surface.toRiemannAtlas) (z : ℂ) :
    torusCoverBeltramiValue τ (μ - ν) z =
      torusCoverBeltramiValue τ μ z - torusCoverBeltramiValue τ ν z := by
  let A := (normalizedTorusModel τ).surface.toRiemannAtlas
  let p := (normalizedTorusModel τ).projection
  let c := A.cover (p z)
  let e : BeltramiDifferential.Chart A := ⟨c.choose, c.choose_spec.1⟩
  let w : e.val.target := ⟨e.val (p z), e.val.map_source c.choose_spec.2⟩
  let d := deriv (e.val ∘ p) z
  change (μ.coeff e w - ν.coeff e w) * conj d / d =
    μ.coeff e w * conj d / d - ν.coeff e w * conj d / d
  ring

/-- The norm of the actual plane coefficient difference is controlled by the
original source-atlas Banach norm, uniformly on the entire plane. -/
theorem norm_torusCoverBeltramiValue_toTensor_sub_le (τ : ℍ)
    (μ ν : BeltramiDifferential.BanachSpace (normalizedClosedTorus τ).toRiemannAtlas) (z : ℂ) :
    ‖torusCoverBeltramiValue τ (BeltramiDifferential.toTensor μ) z -
      torusCoverBeltramiValue τ (BeltramiDifferential.toTensor ν) z‖ ≤ ‖μ - ν‖ := by
  have hsub : BeltramiDifferential.toTensor (μ - ν) =
      BeltramiDifferential.toTensor μ - BeltramiDifferential.toTensor ν := by
    apply BeltramiDifferential.ext
    intro e w
    rfl
  calc
    _ = ‖torusCoverBeltramiValue τ
        (BeltramiDifferential.toTensor μ - BeltramiDifferential.toTensor ν) z‖ :=
      congrArg norm (torusCoverBeltramiValue_sub τ _ _ z).symm
    _ = ‖torusCoverBeltramiValue τ (BeltramiDifferential.toTensor (μ - ν)) z‖ :=
      congrArg (fun η : BeltramiDifferential
        (normalizedTorusModel τ).surface.toRiemannAtlas =>
          ‖torusCoverBeltramiValue τ η z‖) hsub.symm
    _ ≤ ‖μ - ν‖ := norm_torusCoverBeltramiValue_toTensor_le τ (μ - ν) z

/-- A differentiable genuine plane lift has precisely the pulled-back original
Beltrami tensor. No replacement atlas or constant chart derivative is used. -/
theorem torusCoverBeltramiValue_smooth_lift (τ : ℍ)
    {b : Basis (Fin 2) ℝ ℂ} (U : ComplexTorusModel b)
    (f : SmoothSurfaceEquiv (normalizedTorusModel τ).surface U.surface)
    (hf : PreservesComplexOrientation (normalizedTorusModel τ).surface.toRiemannAtlas
      U.surface.toRiemannAtlas f.toHomeomorph)
    (F : ℂ → ℂ) (hcover : ∀ z, U.projection (F z) =
      f.toHomeomorph ((normalizedTorusModel τ).projection z))
    (z : ℂ) (hFd : DifferentiableAt ℝ F z) :
    torusCoverBeltramiValue τ (f.beltrami hf) z = LiZhongQC.complexDilatation F z := by
  let A := (normalizedTorusModel τ).surface.toRiemannAtlas
  let p := (normalizedTorusModel τ).projection
  let c := A.cover (p z)
  let e : BeltramiDifferential.Chart A := ⟨c.choose, c.choose_spec.1⟩
  have he : p z ∈ e.val.source := c.choose_spec.2
  let d := U.surface.cover (f.toHomeomorph (p z))
  let g : BeltramiDifferential.Chart U.surface.toRiemannAtlas := ⟨d.choose, d.choose_spec.1⟩
  have hg : f.toHomeomorph (p z) ∈ g.val.source := d.choose_spec.2
  have hgq : U.projection (F z) ∈ g.val.source := by rw [hcover z]; exact hg
  let r : ℂ → ℂ := e.val ∘ p
  let s : ℂ → ℂ := g.val ∘ U.projection
  let H : ℂ → ℂ := riemannChartMap e.val f.toHomeomorph g.val
  have hr : DifferentiableAt ℂ r z :=
    ((normalizedTorusModel τ).chart_projection_analytic e.val e.property z he).differentiableAt
  have hdr : deriv r z ≠ 0 := normalizedTorusCoverChart_deriv_ne_zero τ e z he
  have hs : DifferentiableAt ℂ s (F z) :=
    (U.chart_projection_analytic g.val g.property (F z) hgq).differentiableAt
  have hds : deriv s (F z) ≠ 0 :=
    U.chart_projection_deriv_ne_zero g.val g.property (F z) hgq
  have hzH : r z ∈ riemannChartMapDomain e.val f.toHomeomorph g.val := by
    refine ⟨e.val.map_source he, ?_⟩
    change f.toHomeomorph (e.val.symm (e.val (p z))) ∈ g.val.source
    rwa [e.val.left_inv he]
  have hH : DifferentiableAt ℝ H (r z) :=
    ((f.chartMap_contDiffOn_real e.val e.property g.val g.property).differentiableOn
      one_ne_zero).differentiableAt
        ((riemannChartMapDomain_isOpen e.val f.toHomeomorph g.val
          f.toHomeomorph.continuous).mem_nhds hzH)
  let w : e.val.target := ⟨e.val (p z), e.val.map_source he⟩
  have hgw : f.toHomeomorph (e.val.symm w.val) ∈ g.val.source := by
    simpa only [w, e.val.left_inv he] using hg
  have hμ := f.beltrami_coeff_eq_chartDilatation hf e w g.val g.property hgw
  have hp : Continuous p := (normalizedTorusModel τ).analytic_projection.1
  have heq : H ∘ r =ᶠ[𝓝 z] s ∘ F := by
    filter_upwards [(e.val.open_source.preimage hp).mem_nhds he] with v hv
    change g.val (f.toHomeomorph (e.val.symm (e.val (p v)))) = g.val (U.projection (F v))
    rw [e.val.left_inv hv, hcover v]
  have hcomp : LiZhongQC.complexDilatation (H ∘ r) z =
      LiZhongQC.complexDilatation (s ∘ F) z := by
    have hderiv := heq.fderiv_eq (𝕜 := ℝ)
    simp only [LiZhongQC.complexDilatation, LiZhongQC.dz, LiZhongQC.dzbar, hderiv]
  change (f.beltrami hf).coeff e w * conj (deriv r z) / deriv r z = _
  rw [hμ]
  calc
    LiZhongQC.complexDilatation H (r z) * conj (deriv r z) / deriv r z =
        LiZhongQC.complexDilatation (H ∘ r) z := by
      simpa only [mul_div_assoc] using
        (LiZhongQC.complexDilatation_comp_conformal_right hr hdr hH).symm
    _ = LiZhongQC.complexDilatation (s ∘ F) z := hcomp
    _ = LiZhongQC.complexDilatation F z :=
      LiZhongQC.complexDilatation_comp_conformal_left hFd hs hds

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
