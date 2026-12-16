module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodInjective
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodSurjective
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodContinuous
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePlaneLiftQC
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneLiftedBeltrami
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneNormalizedSolutionContinuity
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneSmoothPeriodMarking
public import LowDimensionalTopology.Geometry.Teichmuller.RealizedBeltrami
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Sequences

/-!
# The original marked-torus period homeomorphism

The actual normalized plane solution of each realized coefficient takes the
original second period to the marked target period. Uniform coefficient
continuity therefore gives continuity of the period on realized coefficients,
and the existing coinduced topology descends it to the original quotient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- The original period of a marked surface is the value at the original
second period of its genuine normalized plane Beltrami solution. -/
theorem normalizedSolution_for_original_period (τ₀ σ : ℍ)
    (M : MarkedRiemannSurface.{0, 0} (normalizedClosedTorus τ₀))
    (hclass : TeichmullerSpace.mk M = normalizedFamilyPoint τ₀ σ) :
    ∃ H : ℂ → ℂ,
      LiZhongQC.IsNormalizedSolution H
        (torusCoverBeltramiValue τ₀
          (BeltramiDifferential.toTensor M.beltramiCoefficient)) ∧
      H (τ₀ : ℂ) = (σ : ℂ) := by
  change TeichmullerSpace.mk M = TeichmullerSpace.mk (normalizedMarkedFamily τ₀ σ) at hclass
  obtain ⟨e, he, hhom⟩ :=
    (TeichmullerSpace.mk_eq_mk_iff M (normalizedMarkedFamily τ₀ σ)).mp hclass
  let T := normalizedTorusModel τ₀
  let U := normalizedTorusModel σ
  let E := SmoothSurfaceEquiv.ofConformalHomeomorph M.surface.toRiemannSurface U.surface e he
  let f := M.marking.trans E
  have hf : PreservesComplexOrientation T.surface.toRiemannAtlas U.surface.toRiemannAtlas
      f.toHomeomorph :=
    (analyticHomeomorph_preservesComplexOrientation e he).comp
      M.orientation_preserving M.marking.toHomeomorph.continuous
  have hcoeff : f.beltrami hf = M.beltramiTensor := by
    symm
    exact (M.marking.beltrami_eq_iff_exists_analytic_homeomorph f
      M.orientation_preserving hf).2
      ⟨e, he, riemannAnalyticMap_homeomorph_symm e he, fun _ => rfl⟩
  obtain ⟨F, _A, hF, _hdet, _hΛ, _hperiod⟩ :=
    smoothTorusMap_period_displacement T U f hf
  let fm : C(ComplexTorusCarrier, ComplexTorusCarrier) := ContinuousMap.ofClass f.toHomeomorph
  let gm : C(ComplexTorusCarrier, ComplexTorusCarrier) :=
    ContinuousMap.ofClass (periodMarking τ₀ σ).toHomeomorph
  let Fc : C(ℂ, ℂ) := ⟨F, F.continuous⟩
  let Gc : C(ℂ, ℂ) := ⟨periodChange τ₀ σ, (periodChange τ₀ σ).continuous⟩
  have hFc : U.projection ∘ Fc = fm ∘ T.projection := funext hF
  have hGc : U.projection ∘ Gc = gm ∘ T.projection := by
    funext z
    exact ((periodMarking_spec τ₀ σ).2 z).symm
  change ContinuousMap.Homotopic fm gm at hhom
  obtain ⟨C, hC⟩ := (T.homotopic_iff_transported_basis_loops U fm gm).mp hhom
  have hdispl (i : Fin 2) :
      Fc (normalizedTorusBasis τ₀ i) - Fc 0 =
        Gc (normalizedTorusBasis τ₀ i) - Gc 0 :=
    T.lift_displacement_eq_of_transported_loop U fm gm Fc Gc hFc hGc
      (normalizedTorusBasis τ₀ i) (Submodule.subset_span (Set.mem_range_self i)) C (hC i)
  have hFone : F 1 - F 0 = 1 := by
    have hb : F (normalizedTorusBasis τ₀ 0) - F 0 = normalizedTorusBasis σ 0 := by
      simpa only [Fc, Gc, ContinuousMap.coe_mk, periodChange_basis, map_zero, sub_zero]
        using hdispl 0
    simpa only [normalizedTorusBasis_zero] using hb
  have hFperiod : F (τ₀ : ℂ) - F 0 = (σ : ℂ) := by
    have hb : F (normalizedTorusBasis τ₀ 1) - F 0 = normalizedTorusBasis σ 1 := by
      simpa only [Fc, Gc, ContinuousMap.coe_mk, periodChange_basis, map_zero, sub_zero]
        using hdispl 1
    simpa only [normalizedTorusBasis_one] using hb
  have hFqc := smooth_plane_lift_isKQC T U f hf F hF
  let H : ℂ → ℂ := fun z => F z - F 0
  have hpost := LiZhongQC.isKQC_one_of_conformal isOpen_univ
    (LiZhongQC.nxE_affine_isConformalOnto (a := 1) (b := F 0) one_ne_zero)
  have hHqc : LiZhongQC.IsKQC H univ
      ((1 + (f.beltrami hf).supNorm) / (1 - (f.beltrami hf).supNorm)) := by
    have hcomp := LiZhongQC.thm7_1_comp hFqc hpost (subset_univ _)
    change LiZhongQC.IsKQC ((fun w : ℂ => (w - F 0) / 1) ∘ F) univ
      (((1 + (f.beltrami hf).supNorm) / (1 - (f.beltrami hf).supNorm)) * 1) at hcomp
    rw [mul_one] at hcomp
    apply LiZhongQC.ad_isKQC_congr hcomp
    intro z _
    exact (div_one (F z - F 0)).symm
  refine ⟨H, ⟨⟨_, hHqc⟩, ?_, ?_, hFone, ?_⟩, hFperiod⟩
  · apply Set.eq_univ_of_forall
    intro w
    refine ⟨F.symm (w + F 0), mem_univ _, ?_⟩
    simp only [H, F.apply_symm_apply, add_sub_cancel_right]
  · exact sub_self _
  · have hFd : ∀ᵐ z ∂volume, DifferentiableAt ℝ F z := by
      simpa only [Measure.restrict_univ] using LiZhongQC.thm9_3_differentiable_ae hFqc
    filter_upwards [hFd] with z hz
    have ht : HasDerivAt (fun w : ℂ => w - F 0) 1 (F z) :=
      (hasDerivAt_id (F z)).sub_const (F 0)
    have htz : deriv (fun w : ℂ => w - F 0) (F z) ≠ 0 := by
      rw [ht.deriv]
      exact one_ne_zero
    have hd : LiZhongQC.complexDilatation H z = LiZhongQC.complexDilatation F z :=
      LiZhongQC.complexDilatation_comp_conformal_left hz ht.differentiableAt htz
    rw [hd]
    have hμ := torusCoverBeltramiValue_smooth_lift τ₀ U f hf F hF z hz
    have htensor : BeltramiDifferential.toTensor M.beltramiCoefficient =
        M.beltramiTensor := BeltramiDifferential.toTensor_ofTensor _
    exact hμ.symm.trans (congrArg
      (fun μ : BeltramiDifferential (normalizedTorusModel τ₀).surface.toRiemannAtlas =>
        torusCoverBeltramiValue τ₀ μ z) (hcoeff.trans htensor.symm))

/-- The bijection is the same original normalized marked-surface family. -/
def normalizedPeriodEquiv (τ₀ : ℍ) :
    ℍ ≃ TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀) :=
  Equiv.ofBijective (normalizedFamilyPoint τ₀)
    ⟨normalizedFamilyPoint_injective τ₀, normalizedFamilyPoint_surjective τ₀⟩

private theorem realizedPeriodSolution_exists (τ₀ : ℍ)
    (μ : RealizedBeltramiCoefficients.{0, 0} (normalizedClosedTorus τ₀)) :
    ∃ H : ℂ → ℂ,
      LiZhongQC.IsNormalizedSolution H
        (torusCoverBeltramiValue τ₀ (BeltramiDifferential.toTensor μ.val)) ∧
      H (τ₀ : ℂ) = ((normalizedPeriodEquiv τ₀).symm
        (RealizedBeltramiCoefficients.beta μ) : ℂ) := by
  have hclass : TeichmullerSpace.mk μ.representative =
      normalizedFamilyPoint τ₀
        ((normalizedPeriodEquiv τ₀).symm (RealizedBeltramiCoefficients.beta μ)) :=
    ((normalizedPeriodEquiv τ₀).apply_symm_apply
      (RealizedBeltramiCoefficients.beta μ)).symm
  have h := normalizedSolution_for_original_period τ₀ _ μ.representative hclass
  rwa [μ.representative_coefficient] at h

private def realizedPeriodSolution (τ₀ : ℍ)
    (μ : RealizedBeltramiCoefficients.{0, 0} (normalizedClosedTorus τ₀)) : ℂ → ℂ :=
  (realizedPeriodSolution_exists τ₀ μ).choose

private theorem realizedPeriodSolution_spec (τ₀ : ℍ)
    (μ : RealizedBeltramiCoefficients.{0, 0} (normalizedClosedTorus τ₀)) :
    LiZhongQC.IsNormalizedSolution (realizedPeriodSolution τ₀ μ)
      (torusCoverBeltramiValue τ₀ (BeltramiDifferential.toTensor μ.val)) ∧
    realizedPeriodSolution τ₀ μ (τ₀ : ℂ) =
      ((normalizedPeriodEquiv τ₀).symm (RealizedBeltramiCoefficients.beta μ) : ℂ) :=
  (realizedPeriodSolution_exists τ₀ μ).choose_spec

private theorem realizedPeriodSolution_eval (τ₀ : ℍ)
    (μ : RealizedBeltramiCoefficients.{0, 0} (normalizedClosedTorus τ₀)) :
    realizedPeriodSolution τ₀ μ (τ₀ : ℂ) =
      ((normalizedPeriodEquiv τ₀).symm (RealizedBeltramiCoefficients.beta μ) : ℂ) :=
  (realizedPeriodSolution_spec τ₀ μ).2

/-- The inverse period map is continuous in the original realized-coefficient
coinduced topology of the original marked-surface quotient. -/
theorem continuous_normalizedPeriodInverse (τ₀ : ℍ) :
    Continuous (normalizedPeriodEquiv τ₀).symm := by
  apply (RealizedBeltramiCoefficients.continuous_from_teichmuller_iff _).2
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  apply continuous_iff_seqContinuous.mpr
  intro μn μ₀ hlim
  have hv : Tendsto (fun n => (μn n).val) atTop (𝓝 μ₀.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlim
  let k : ℝ := (‖μ₀.val‖ + 1) / 2
  have hk₀ : 0 ≤ k := by dsimp only [k]; positivity
  have hk : k < 1 := by dsimp only [k]; linarith [μ₀.norm_lt_one]
  have hμ₀k : ‖μ₀.val‖ < k := by dsimp only [k]; linarith [μ₀.norm_lt_one]
  have hbound : ∀ᶠ n in atTop, ∀ z : ℂ,
      ‖torusCoverBeltramiValue τ₀ (BeltramiDifferential.toTensor (μn n).val) z‖ ≤ k := by
    filter_upwards [hv.norm.eventually (gt_mem_nhds hμ₀k)] with n hn z
    exact (norm_torusCoverBeltramiValue_toTensor_le τ₀ (μn n).val z).trans hn.le
  have herr : Tendsto (fun n => ‖(μn n).val - μ₀.val‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hv.sub_const μ₀.val).norm
  have h := normalizedSolution_tendsto_of_uniform_error
    (fun n => (realizedPeriodSolution_spec τ₀ (μn n)).1)
    (realizedPeriodSolution_spec τ₀ μ₀).1 hk₀ hk
    (fun z => (norm_torusCoverBeltramiValue_toTensor_le τ₀ μ₀.val z).trans hμ₀k.le)
    hbound (fun n => norm_nonneg ((μn n).val - μ₀.val))
    (fun n z => norm_torusCoverBeltramiValue_toTensor_sub_le τ₀ (μn n).val μ₀.val z)
    herr (τ₀ : ℂ)
  change Tendsto (fun n =>
    ((normalizedPeriodEquiv τ₀).symm (RealizedBeltramiCoefficients.beta (μn n)) : ℂ))
    atTop (𝓝 ((normalizedPeriodEquiv τ₀).symm (RealizedBeltramiCoefficients.beta μ₀) : ℂ))
  simpa only [realizedPeriodSolution_eval] using h

/-- The actual normalized family is a homeomorphism for the original
smooth-marked quotient and its unchanged coefficient quotient topology. -/
theorem originalGenusOnePeriodCoordinates (τ₀ : ℍ) :
    ∃ E : @Homeomorph ℍ (TeichmullerSpace.{0, 0} (normalizedClosedTorus τ₀))
        inferInstance (TeichmullerSpace.beltramiTopology (normalizedClosedTorus τ₀)),
      ∀ σ : ℍ, E σ = normalizedFamilyPoint τ₀ σ := by
  refine ⟨⟨normalizedPeriodEquiv τ₀, continuous_normalizedFamilyPoint τ₀,
    continuous_normalizedPeriodInverse τ₀⟩, ?_⟩
  intro σ
  rfl

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
