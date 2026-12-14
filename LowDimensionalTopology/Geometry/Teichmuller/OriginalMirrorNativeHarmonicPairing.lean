module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorHarmonicDirections
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorDiscFundamentalDomain
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyMixedPairing

/-!
# The actual native harmonic pairing under mirror reflection

The projected source integral can be evaluated on the image of any genuine
source domain. Applying this to the conjugate of the mirror's actual chosen
domain gives the native harmonic pairing identity at every coefficient and
in every compatible direction. Independent chosen domains are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami LiZhongQC Hyperbolic WeilPetersson

/-- The same source harmonic transport can be integrated on the actual
normalized image of every genuine source domain of its full group. -/
theorem harmonicProjD_RnmD_sourceDomain_eq_nativeHarmonicPairing
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (κ : ℂ → ℂ) (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    {S : Set ℂ}
    (hS : TakhtajanTeo.IsFundDomainOn (DiskPoincare.liftedDiscGroup Γ) unitDisc S)
    (μ η : Space Γ) :
    (∫ z in TakhtajanTeo.wD κ '' S,
      TakhtajanTeo.harmonicProjD (TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ) z *
        conj (TakhtajanTeo.harmonicProjD (TakhtajanTeo.RnmD (cayleyBeltrami η.val) κ) z) *
          TakhtajanTeo.rho z) =
      beltramiPairing F
        (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
          (deformedTargetCover R hgenus hΓ hp ν)
          (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
          (gammaDerivative hΓ ν μ)).val
        (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
          (deformedTargetCover R hgenus hΓ hp ν)
          (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
          (gammaDerivative hΓ ν η)).val := by
  obtain ⟨A, hA, hWA⟩ := nativeCayleyMap_source_normalization_of_ae ν κ hκae
  let U := nativeCayleyMap ν '' S
  have hU : TakhtajanTeo.IsFundDomainOn
      (DiskPoincare.liftedDiscGroup (deformedGroup hΓ ν)) unitDisc U :=
    nativeCayleyMap_sourceFundDomain_image hΓ ν hS
  have hdom : TakhtajanTeo.wD κ '' S = A '' U := by
    dsimp only [U]
    rw [Set.image_image]
    apply Set.image_congr
    intro z hz
    exact hWA z (hS.2.1 hz)
  rw [hdom]
  exact (conformal_disc_pairing hA hU.1 hU.2.1
    (harmonicProjD_RnmD_eq_nativeHarmonicTransport_ae
      R hp hgenus hΓ ν P F hF κ hκae A hA hWA μ)
    (harmonicProjD_RnmD_eq_nativeHarmonicTransport_ae
      R hp hgenus hΓ ν P F hF κ hκae A hA hWA η)).trans
    (cayley_compatible_integral_eq_pairing (deformedGroup_spec hΓ ν).1 P F hF hU
      (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
        (deformedTargetCover R hgenus hΓ hp ν)
        (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
        (gammaDerivative hΓ ν μ))
      (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
        (deformedTargetCover R hgenus hΓ hp ν)
        (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
        (gammaDerivative hΓ ν η)))

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open Surfaces GammaMeasurableBeltrami LiZhongQC Hyperbolic WeilPetersson
open NormalizedCoefficientTransport TakhtajanTeo DiskPoincare

variable {X Xσ : Type} [TopologicalSpace X] [TopologicalSpace Xσ]
    (R : ClosedRiemannSurface X) (Rσ : ClosedRiemannSurface Xσ)
    {Γ Γσ : Subgroup Deck} {p : ℍ → X} {pσ : ℍ → Xσ}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hpσ : let := Rσ.toRiemannAtlas.toChartedSpace; IsUniformization Γσ pσ)
    {g gσ : ℕ} (hgenus : R.HasGenus g) (hgenusσ : Rσ.HasGenus gσ)
    (hΓ : IsFuchsian Γ) (hΓσ : IsFuchsian Γσ)
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (ht : ∀ γ₀ ∈ Γ, ∃ γ ∈ Γσ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (ν : Ball Γ)

local notation "νσ" => fromSourceGamma
  (BersWeighted.fixedBersReflectionGamma σ hσ hs (toSourceGamma ν))
local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "Yσ" => deformedNativeSurface Rσ hgenusσ hΓσ hpσ νσ
local notation "pY" => deformedTargetCover R hgenus hΓ hp ν
local notation "pYσ" => deformedTargetCover Rσ hgenusσ hΓσ hpσ νσ
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "hpYσ" => deformedNativeSurface_uniformization Rσ hgenusσ hΓσ hpσ νσ
local notation "Tσ" => nativeMirrorDirection σ hσ hs

include ht in
/-- Mirror reflection conjugates the actual native harmonic Hermitian
pairing at every coefficient and for every pair of compatible directions. -/
theorem nativeHarmonicPairing_nativeMirrorDirection
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (Pσ : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓσ νσ).map realSLMobius))
    (Fσ : Set ℍ) (hFσ : Fuchsian.IsHalfPlaneFundamentalRegion Pσ Fσ)
    (μ η : Space Γ) :
    beltramiPairing Fσ
        (NativePetersson.harmonicProjection Yσ Pσ pYσ hpYσ Fσ hFσ
          (gammaDerivative hΓσ νσ (Tσ μ))).val
        (NativePetersson.harmonicProjection Yσ Pσ pYσ hpYσ Fσ hFσ
          (gammaDerivative hΓσ νσ (Tσ η))).val =
      conj (beltramiPairing F
        (NativePetersson.harmonicProjection Y P pY hpY F hF (gammaDerivative hΓ ν μ)).val
        (NativePetersson.harmonicProjection Y P pY hpY F hF (gammaDerivative hΓ ν η)).val) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := Rσ.toRiemannAtlas.toChartedSpace
  let Sσ := fundDomainOn (liftedDiscGroup Γσ) unitDisc
  have hSσ : IsFundDomainOn (liftedDiscGroup Γσ) unitDisc Sσ := by
    obtain ⟨F₀, hF₀⟩ := exists_sourceHalfPlaneFundamentalRegion hΓσ (s27g_actsFreely hpσ)
    apply isFundDomainOn_fundDomainOn_of_exists
    exact ⟨cayleyRegion F₀,
      cayleyRegion_sourceFundDomain (sourceHalfPlaneFuchsianGroup hΓσ) F₀ hF₀⟩
  have hS := nativeMirror_sourceFundDomain σ hσ hs ht hSσ
  have hκσ := nativeCayleyCoefficient_fixedBersReflectionGamma σ hσ hs ν
  have hmirror := gGamma_cayley_eq_nativeHarmonicPairing Rσ hpσ hgenusσ hΓσ νσ
    Pσ Fσ hFσ (s27g_actsFreely hpσ) (conjugateReflection (nativeCayleyCoefficient ν))
    hκσ (Tσ μ) (Tσ η)
  have hreflection := harmonicProjD_RnmD_nativeMirrorDirection_pairing
    σ hσ hs ν μ η (conj '' Sσ)
  have hconj : conj '' (conj '' Sσ) = Sσ := by
    rw [Set.image_image]
    simp only [Complex.conj_conj, Set.image_id']
  rw [hconj] at hreflection
  have horiginal := harmonicProjD_RnmD_sourceDomain_eq_nativeHarmonicPairing
    R hp hgenus hΓ ν P F hF (nativeCayleyCoefficient ν) Filter.EventuallyEq.rfl hS μ η
  exact hmirror.symm.trans (hreflection.trans (congrArg conj horiginal))

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
