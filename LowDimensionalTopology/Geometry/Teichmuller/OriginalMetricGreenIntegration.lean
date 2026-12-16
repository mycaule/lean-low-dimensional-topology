module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSmoothMetricAreaMeasure
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenFlux
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenIntegral
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenPartition

/-!
# Integrating the original metric flux on a closed surface

Each original-chart partition weight gives a compactly supported plane flux.
The integral of its ordinary directional derivatives is zero. The finite
partition then cancels the scalar directional derivatives on the surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces AtlasMetricConstruction
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- A single subordinate original-chart weight satisfies the integrated
product rule for the actual metric area and native flux vector field. -/
theorem integral_chart_balance_eq_zero (g : SmoothSurfaceMetric R.toRiemannSurface)
    (F : X → ℝ) (hF : Continuous F) (p : X) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    letI : MeasurableSpace X := borel X
    let μ : Measure X := (originalSmoothMetricAreaMeasure R g).exists.choose
    let e : OriginalComplexChart R.toRiemannSurface :=
      ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
    ∀ (W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (_ : ∀ z ∈ e.val.target,
        metricAreaDensity g e z * F (e.val.symm z) =
          2 * ∑ j : Fin 2, fderiv ℝ
            (fun w => metricAreaDensity g e w *
              vectorCoefficient R.toRiemannSurface e W w j) z (Complex.basisOneI j))
      (P : X → ℝ) (_ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ P)
      (_ : tsupport P ⊆ e.val.source),
      ∫ x, P x * F x + 2 * scalarDirectional R.toRiemannSurface P W x ∂μ = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : CompactSpace X := R.compactSpace
  let μ : Measure X := (originalSmoothMetricAreaMeasure R g).exists.choose
  let e : OriginalComplexChart R.toRiemannSurface :=
    ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
  dsimp only
  intro W hflux P hP hsupport
  let ρ := metricAreaDensity g e
  let C := vectorCoefficient R.toRiemannSurface e W
  let D := scalarDirectional R.toRiemannSurface P W
  let H : X → ℝ := fun x => P x * F x + 2 * D x
  let ψ : Fin 2 → ℂ → ℝ := fun j => chartLocalize e.val P (fun z => ρ z * C z j)
  have hD : Continuous D := (scalarDirectional_contMDiff R.toRiemannSurface P hP W).continuous
  have hH : Continuous H := (hP.continuous.mul hF).add (continuous_const.mul hD)
  have hPcoord : ContDiffOn ℝ ∞ (fun z => P (e.val.symm z)) e.val.target :=
    contDiffOn_scalar_in_chart R.toRiemannSurface e hP
  have hρC (j : Fin 2) : ContDiffOn ℝ ∞ (fun z => ρ z * C z j) e.val.target :=
    (metricAreaDensity_contDiffOn R.toRiemannSurface g e).mul
      (vectorCoefficient_contDiffOn R.toRiemannSurface e W j)
  have hψ (j : Fin 2) : ContDiff ℝ ∞ (ψ j) :=
    chartLocalize_contDiff e.val P _ hsupport (hPcoord.mul (hρC j))
  have hψsupport (j : Fin 2) : HasCompactSupport (ψ j) :=
    chartLocalize_hasCompactSupport e.val P _ hsupport
  have hdψ (j : Fin 2) : Integrable (fun z => fderiv ℝ (ψ j) z (Complex.basisOneI j)) := by
    have hc := ((hψ j).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_fderiv_apply one_ne_zero
    exact (hc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      ((hψsupport j).fderiv_apply (𝕜 := ℝ) (Complex.basisOneI j))
  have hdψzero (j : Fin 2) (z : ℂ) (hz : z ∉ e.val.target) :
      fderiv ℝ (ψ j) z (Complex.basisOneI j) = 0 := by
    have hs : z ∉ tsupport (ψ j) := by
      intro hs
      rcases chartLocalize_tsupport_subset e.val P _ hsupport hs with ⟨x, hx, hxe⟩
      exact hz (hxe ▸ e.val.map_source (hsupport hx))
    rw [fderiv_of_notMem_tsupport ℝ hs, zero_apply]
  have hdψintegral (j : Fin 2) :
      (∫ z in e.val.target, fderiv ℝ (ψ j) z (Complex.basisOneI j)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hdψzero j)]
    exact integral_directionalDeriv_eq_zero (ψ j) ((hψ j).of_le (by simp))
      (hψsupport j) (Complex.basisOneI j)
  have hlocal (z : ℂ) (hz : z ∈ e.val.target) :
      H (e.val.symm z) * ρ z =
        2 * ∑ j : Fin 2, fderiv ℝ (ψ j) z (Complex.basisOneI j) := by
    have hp := (hPcoord.contDiffAt (e.val.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hderiv (j : Fin 2) :
        fderiv ℝ (ψ j) z (Complex.basisOneI j) =
          P (e.val.symm z) * fderiv ℝ (fun w => ρ w * C w j) z (Complex.basisOneI j) +
            ρ z * C z j * fderiv ℝ (fun w => P (e.val.symm w)) z (Complex.basisOneI j) := by
      have hnear : ψ j =ᶠ[𝓝 z] fun w => P (e.val.symm w) * (ρ w * C w j) := by
        filter_upwards [e.val.open_target.mem_nhds hz] with w hw
        exact chartLocalize_eq e.val P _ hw
      rw [hnear.fderiv_eq, fderiv_fun_mul hp
        (((hρC j).contDiffAt (e.val.open_target.mem_nhds hz)).differentiableAt (by simp))]
      simp only [add_apply, smul_apply, smul_eq_mul]
    have hd : D (e.val.symm z) =
        ∑ j : Fin 2, C z j * fderiv ℝ (fun w => P (e.val.symm w)) z (Complex.basisOneI j) :=
      scalarDirectional_eq_coordinate_sum R.toRiemannSurface e P hP W z hz
    have hf := hflux z hz
    change ρ z * F (e.val.symm z) = _ at hf
    change (P (e.val.symm z) * F (e.val.symm z) + 2 * D (e.val.symm z)) * ρ z = _
    rw [hd]
    simp only [hderiv, Fin.sum_univ_two] at hf ⊢
    nlinarith only [congrArg (fun t : ℝ => P (e.val.symm z) * t) hf]
  have hHzero (x : X) (hx : x ∉ e.val.source) : H x = 0 := by
    have hs : x ∉ tsupport P := fun hs => hx (hsupport hs)
    have hp : P x = 0 := image_eq_zero_of_notMem_tsupport hs
    have hd : D x = 0 := scalarDirectional_eq_zero_off_tsupport R.toRiemannSurface P W x hs
    simp only [H, hp, hd, zero_mul, mul_zero, add_zero]
  change (∫ x, H x ∂μ) = 0
  calc
    (∫ x, H x ∂μ) = ∫ x in e.val.source, H x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hHzero).symm
    _ = ∫ z in e.val.target, H (e.val.symm z) * ρ z :=
      scalar_integral_preferred_chart R g H hH p
    _ = ∫ z in e.val.target,
        2 * ∑ j : Fin 2, fderiv ℝ (ψ j) z (Complex.basisOneI j) :=
      setIntegral_congr_fun e.val.open_target.measurableSet hlocal
    _ = 0 := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => (hdψ j).restrict)]
      simp only [hdψintegral, Finset.sum_const_zero, mul_zero]

/-- An actual native flux with the displayed original Gram-density divergence
has zero total integral on the closed original surface. -/
theorem integral_eq_zero_of_coordinate_flux (g : SmoothSurfaceMetric R.toRiemannSurface)
    (F : X → ℝ) (hF : Continuous F) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    letI : MeasurableSpace X := borel X
    let μ : Measure X := (originalSmoothMetricAreaMeasure R g).exists.choose
    ∀ (W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (_ : ∀ (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ), z ∈ e.val.target →
        metricAreaDensity g e z * F (e.val.symm z) =
          2 * ∑ j : Fin 2, fderiv ℝ
            (fun w => metricAreaDensity g e w *
              vectorCoefficient R.toRiemannSurface e W w j) z (Complex.basisOneI j)),
      ∫ x, F x ∂μ = 0 := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : CompactSpace X := R.compactSpace
  let μ : Measure X := (originalSmoothMetricAreaMeasure R g).exists.choose
  let : IsFiniteMeasure μ := (originalSmoothMetricAreaMeasure R g).exists.choose_spec.1
  dsimp only
  intro W hflux
  obtain ⟨P, s, hsub, _, hsum⟩ := exists_finite_chart_partition R
  let H : X → X → ℝ := fun i x =>
    P i x * F x + 2 * scalarDirectional R.toRiemannSurface (P i) W x
  have hPi (i : X) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (P i) := (P i).contMDiff
  have hH (i : X) : Continuous (H i) :=
    ((hPi i).continuous.mul hF).add (continuous_const.mul
      (scalarDirectional_contMDiff R.toRiemannSurface (P i) (hPi i) W).continuous)
  have hI (i : X) : Integrable (H i) μ := by
    have hi := ContinuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ
      (hH i).continuousOn (μ := μ)
    simpa only [IntegrableOn, Measure.restrict_univ] using hi
  have hzero (i : X) : (∫ x, H i x ∂μ) = 0 :=
    integral_chart_balance_eq_zero R g F hF i W
      (hflux ⟨chartAt ℂ i, chart_mem_atlas ℂ i⟩) (P i) (hPi i) (hsub i)
  have hpoint (x : X) : ∑ i ∈ s, H i x = F x := by
    have hd := sum_scalarDirectional_eq_zero R.toRiemannSurface s (fun i => P i)
      (fun i _ => hPi i) hsum W x
    simp only [H, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum x, hd,
      one_mul, mul_zero, add_zero]
  calc
    (∫ x, F x ∂μ) = ∫ x, ∑ i ∈ s, H i x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (hpoint x).symm)
    _ = ∑ i ∈ s, ∫ x, H i x ∂μ := integral_finsetSum s fun i _ => hI i
    _ = 0 := by simp only [hzero, Finset.sum_const_zero]

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
