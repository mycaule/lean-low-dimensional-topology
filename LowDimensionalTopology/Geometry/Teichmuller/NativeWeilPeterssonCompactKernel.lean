/-
The target formula is s8g_c_line2U of TakhtajanTeo/Ch1/S8Gamma85.lean,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0; source credits 下属1).
The proof reuses this project's actual native harmonic self-adjointness and
Jacobian transport, with the QCSetIntegral adaptation replacing the source's
pointwise differentiability and global density-bound steps.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscNonzero
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicPulledQuadraticRiesz
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNormalizedFundamentalRegion
public import LowDimensionalTopology.Geometry.Teichmuller.SourceCompactFundamentalDomain
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.RegionIntegral
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.QCSetIntegral

/-! # The unchanged WP pairing as the actual kernel integral on a closed region

The actual normalized map transports the original genuine region to the same
deformed group. Native harmonic self-adjointness removes one projection;
two QC changes of variables and the actual derivative transport give the
double kernel. The open region and its closed planar domain have the same
integral. No pointwise spatial differentiability or density bound is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami LiZhongQC Hyperbolic WeilPetersson

variable {Γ : Subgroup Deck}

private theorem gammaDerivative_planar_jacobian_conj_ae
    (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) (μ : Space Γ) :
    ∀ᵐ z ∂(volume.restrict upperHalf),
      (jacobian (normalizedMap ν) z : ℂ) *
          conj (planeRepresentative (gammaDerivative hΓ ν μ).val (normalizedMap ν z)) =
        conj (planeRepresentative μ.val z) * conj (dz (normalizedMap ν) z) ^ 2 := by
  apply ae_plane_iff.mpr
  filter_upwards [TeichmullerSpace.gammaDerivative_jacobian_conj hΓ ν μ] with z hz
  have he : normalizedMap ν (z : ℂ) = (normalizedUpperEquiv ν z : ℂ) := rfl
  rw [he, planeRepresentative_coe, planeRepresentative_coe]
  exact hz

private theorem gammaDerivative_planar_jacobian_ae
    (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) (μ : Space Γ) :
    ∀ᵐ z ∂(volume.restrict upperHalf),
      (jacobian (normalizedMap ν) z : ℂ) *
          planeRepresentative (gammaDerivative hΓ ν μ).val (normalizedMap ν z) =
        planeRepresentative μ.val z * dz (normalizedMap ν) z ^ 2 := by
  filter_upwards [gammaDerivative_planar_jacobian_conj_ae hΓ ν μ] with z hz
  simpa only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj] using congrArg conj hz

private theorem normalizedMap_reflected_dz_ae (ν : Ball Γ) :
    ∀ᵐ s ∂(volume.restrict upperHalf),
      dz (normalizedMap ν) (conj s) = conj (dz (normalizedMap ν) s) := by
  obtain ⟨K, hK, _, _, _, hsym, _, _⟩ := normalizedMap_spec ν
  have hd : ∀ᵐ z ∂volume, DifferentiableAt ℝ (normalizedMap ν) z := by
    simpa only [Measure.restrict_univ] using thm9_3_differentiable_ae hK
  filter_upwards [ae_restrict_of_ae hd] with s hs
  have hd' : DifferentiableAt ℝ (normalizedMap ν) (conj (conj s)) := by
    simpa only [Complex.conj_conj] using hs
  have hfun : (fun v => conj (normalizedMap ν (conj v))) = normalizedMap ν := by
    funext v
    rw [hsym, Complex.conj_conj]
  simpa only [hfun, Complex.conj_conj] using (abR_x_dz_dzbar_conj hd').2.1

private theorem normalizedMap_transported_inner_integral
    (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) (μ : Space Γ) (y : ℂ) :
    (∫ w in upperHalf, planeRepresentative (gammaDerivative hΓ ν μ).val w / (w - y) ^ 4) =
      ∫ τ in upperHalf, planeRepresentative μ.val τ * dz (normalizedMap ν) τ ^ 2 /
        (normalizedMap ν τ - y) ^ 4 := by
  obtain ⟨K, hK, _, _, _, _, hU, _⟩ := normalizedMap_spec ν
  have hcv := TakhtajanTeo.QCV.qcv_integral_image_subset_eq hK
    isOpen_upperHalf.measurableSet (subset_univ upperHalf)
    (fun w => planeRepresentative (gammaDerivative hΓ ν μ).val w / (w - y) ^ 4)
  rw [hU] at hcv
  refine hcv.trans ?_
  apply integral_congr_ae
  filter_upwards [gammaDerivative_planar_jacobian_ae hΓ ν μ] with τ hτ
  rw [← mul_div_assoc, hτ]

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hgenus : R.HasGenus g) (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map realSLMobius))
    (U : Set ℍ) (hU : Fuchsian.IsHalfPlaneFundamentalRegion P U)

include R hp hgenus hΓ P hU in
/-- The source gGamma on its unchanged chosen domain is the literal double
kernel on the closed planar domain of any original genuine region. The same
coefficient, full groups, and arbitrary compatible directions are retained. -/
theorem gGamma_cayley_eq_closedPlanar_kernel
    (hfree : ActsFreely Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    (μ η : Space Γ) :
    TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami μ.val) (cayleyBeltrami η.val) κ =
      (12 / Real.pi : ℂ) * ∫ s in Fuchsian.closedPlanarRegion U,
        conj (planeRepresentative η.val s) *
          ∫ τ in upperHalf, planeRepresentative μ.val τ *
            (dz (normalizedMap ν) τ * dz (normalizedMap ν) (conj s) /
              (normalizedMap ν τ - normalizedMap ν (conj s)) ^ 2) ^ 2 := by
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let pY := deformedTargetCover R hgenus hΓ hp ν
  let hpY := deformedNativeSurface_uniformization R hgenus hΓ hp ν
  let Pt := sourceHalfPlaneFuchsianGroup (deformedGroup_spec hΓ ν).1
  let Ut := normalizedUpperHomeomorph ν '' U
  have hUt : Fuchsian.IsHalfPlaneFundamentalRegion Pt Ut :=
    normalizedUpperHomeomorph_fundamentalRegion hΓ ν P Pt U hU
  let μt := gammaDerivative hΓ ν μ
  let ηt := gammaDerivative hΓ ν η
  let H := NativePetersson.harmonicProjection Y Pt pY hpY Ut hUt
  let f := normalizedMap ν
  let S := UpperHalfPlane.coe '' U
  let G : ℂ → ℂ := fun y => conj (planeRepresentative ηt.val y) *
    ∫ w in upperHalf, planeRepresentative μt.val w / (w - conj y) ^ 4
  have hS : MeasurableSet S := (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU.1).measurableSet
  have hSH : S ⊆ upperHalf := by
    rintro _ ⟨z, _, rfl⟩
    exact z.im_pos
  have hUtM : MeasurableSet (UpperHalfPlane.coe '' Ut) :=
    (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap Ut hUt.1).measurableSet
  have hproj : WeilPetersson.beltramiPairing Ut (H μt).val (H ηt).val =
      ∫ y in UpperHalfPlane.coe '' Ut, conj (planeRepresentative ηt.val y) *
        (-2 * bersDerivative (planeRepresentative μt.val) (conj y)) := by
    have h := congrArg conj
      (NativePetersson.harmonicProjection_hermitian_compatibility_planar Y Pt pY hpY Ut hUt
        ηt μt).2.2.2
    rw [WeilPetersson.beltramiPairing_conj, ← integral_conj] at h
    simpa only [map_mul, map_neg, map_ofNat, Complex.conj_conj] using h
  have hrep : TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
      (cayleyBeltrami μ.val) (cayleyBeltrami η.val) κ =
      (12 / Real.pi : ℂ) * ∫ y in UpperHalfPlane.coe '' Ut, G y := by
    rw [gGamma_cayley_eq_nativeHarmonicPairing R hp hgenus hΓ ν Pt Ut hUt hfree κ hκae μ η,
      hproj, ← integral_const_mul]
    apply setIntegral_congr_fun hUtM
    intro y _
    dsimp only [G]
    unfold bersDerivative
    ring
  obtain ⟨K, hK, _, _, _, hsym, _, _⟩ := normalizedMap_spec ν
  have himage : f '' S = UpperHalfPlane.coe '' Ut := by
    rw [Set.image_image, Set.image_image]
    rfl
  have hcv := TakhtajanTeo.QCV.qcv_integral_image_subset_eq hK hS (subset_univ S) G
  rw [himage] at hcv
  have hrow : (fun s => (jacobian f s : ℂ) * G (f s)) =ᵐ[volume.restrict S]
      fun s => conj (planeRepresentative η.val s) *
        ∫ τ in upperHalf, planeRepresentative μ.val τ *
          (dz f τ * dz f (conj s) / (f τ - f (conj s)) ^ 2) ^ 2 := by
    filter_upwards
      [ae_restrict_of_ae_restrict_of_subset hSH (gammaDerivative_planar_jacobian_conj_ae hΓ ν η),
       ae_restrict_of_ae_restrict_of_subset hSH (normalizedMap_reflected_dz_ae ν)] with s hs hds
    dsimp only [G]
    rw [← mul_assoc, hs, normalizedMap_transported_inner_integral hΓ ν μ (conj (f s))]
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun τ => by
      dsimp only [f]
      rw [hsym s, hds]
      simp only [div_pow, mul_pow, ← pow_mul]
      norm_num only [Nat.reduceMul]
      ring
  calc
    _ = (12 / Real.pi : ℂ) * ∫ y in UpperHalfPlane.coe '' Ut, G y := hrep
    _ = (12 / Real.pi : ℂ) * ∫ s in S, (jacobian f s : ℂ) * G (f s) := by rw [hcv]
    _ = (12 / Real.pi : ℂ) * ∫ s in S, conj (planeRepresentative η.val s) *
        ∫ τ in upperHalf, planeRepresentative μ.val τ *
          (dz f τ * dz f (conj s) / (f τ - f (conj s)) ^ 2) ^ 2 :=
      congrArg (fun z : ℂ => (12 / Real.pi : ℂ) * z) (integral_congr_ae hrow)
    _ = _ := congrArg (fun z : ℂ => (12 / Real.pi : ℂ) * z)
      (Fuchsian.integral_openPlanarRegion_eq_closedPlanarRegion hU.1 hU.2.2.2 _)

include R hp hgenus hΓ in
/-- The original closed cover supplies one genuine compact planar domain
on which the same kernel identity holds for every actual coefficient and
every pair of original compatible directions. -/
theorem exists_compact_gGamma_kernel_domain (hfree : ActsFreely Γ) :
    ∃ F : Set ℂ, IsFundamentalDomainH Γ F ∧ IsCompact F ∧
      ∀ (b : Ball Γ) (κ : ℂ → ℂ),
        nativeCayleyCoefficient b =ᵐ[volume.restrict unitDisc] κ →
        ∀ μ η : Space Γ,
          TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
              (cayleyBeltrami μ.val) (cayleyBeltrami η.val) κ =
            (12 / Real.pi : ℂ) * ∫ s in F, conj (planeRepresentative η.val s) *
              ∫ τ in upperHalf, planeRepresentative μ.val τ *
                (dz (normalizedMap b) τ * dz (normalizedMap b) (conj s) /
                  (normalizedMap b τ - normalizedMap b (conj s)) ^ 2) ^ 2 := by
  obtain ⟨V, hV, hCV⟩ := exists_sourceCompactHalfPlaneFundamentalRegion R hΓ hp
  refine ⟨Fuchsian.closedPlanarRegion V,
    Fuchsian.closedPlanarRegion_isFundamentalDomainH (sourceHalfPlaneFuchsianGroup hΓ) hV,
    hCV.image UpperHalfPlane.continuous_coe, ?_⟩
  intro b κ hκ μ η
  exact gGamma_cayley_eq_closedPlanar_kernel R hp hgenus hΓ b
    (sourceHalfPlaneFuchsianGroup hΓ) V hV hfree κ hκ μ η

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
