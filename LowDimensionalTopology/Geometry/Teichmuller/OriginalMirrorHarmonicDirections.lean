module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorNativeCayleyDirections
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalDiscHarmonicReflectionPairing

/-!
# Harmonic transport of the actual reflected native directions

Null-set changes in a direction remain null after the actual normalized
quasiconformal translation. The literal integral projector therefore gives
the exact conjugate formula for the native reflected directions, including
the integration domain transported by the same normalized solution.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open LiZhongQC TakhtajanTeo GammaMeasurableBeltrami WeilPetersson
open NormalizedCoefficientTransport

/-- Almost-everywhere changes of a direction remain almost everywhere equal
after the same admissible normalized right translation. -/
theorem RnmD_direction_congr_ae {κ μ η : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k)
    (hμη : μ =ᵐ[volume.restrict unitDisc] η) :
    RnmD μ κ =ᵐ[volume.restrict unitDisc] RnmD η κ := by
  have hW := wD_spec hk0 hk1 hκ
  have hWinj := discNormalized_injective hW
  obtain ⟨K, hK⟩ := hW.1
  have hsrc : ∀ᵐ z ∂(volume.restrict unitDisc),
      RnmD μ κ (wD κ z) = RnmD η κ (wD κ z) := by
    filter_upwards [hμη] with z hz
    unfold RnmD
    dsimp only
    rw [Function.leftInverse_invFun hWinj z, hz]
  have hWD : IsKQC (wD κ) unitDisc K :=
    nx_isKQC_restrict hK isOpen_ball (subset_univ _)
  have hpush := abT_ae_image hWD (p := fun z => RnmD μ κ z = RnmD η κ z) hsrc
  rwa [wD_image_disc hk0 hk1 hκ] at hpush

/-- The literal source projector depends only on the direction's disc
almost-everywhere class, including its totalized integral. -/
theorem harmonicProjD_direction_congr_ae {μ η : ℂ → ℂ}
    (hμη : μ =ᵐ[volume.restrict unitDisc] η) : harmonicProjD μ = harmonicProjD η := by
  funext z
  have hkernel :
      (fun ζ : ℂ => μ ζ / (1 - ζ * conj z) ^ 4) =ᵐ[volume.restrict unitDisc]
        fun ζ : ℂ => η ζ / (1 - ζ * conj z) ^ 4 := by
    filter_upwards [hμη] with ζ hζ
    rw [hζ]
  unfold harmonicProjD
  rw [integral_congr_ae hkernel]

/-- The harmonic transport of every actual native reflected direction is
the conjugate of the original transport with its unchanged normalization. -/
theorem harmonicProjD_RnmD_nativeMirrorDirection
    {Γ Γσ : Subgroup Deck} (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (ν : Ball Γ) (μ : Space Γ) (z : ℂ) :
    harmonicProjD
        (RnmD (cayleyBeltrami (nativeMirrorDirection σ hσ hs μ).val)
          (conjugateReflection (nativeCayleyCoefficient ν))) (conj z) =
      conj (harmonicProjD (RnmD (cayleyBeltrami μ.val) (nativeCayleyCoefficient ν)) z) := by
  obtain ⟨k, hk0, hk1, hν⟩ := nativeCayleyCoefficient_isBeltrami ν
  rw [harmonicProjD_direction_congr_ae
    (RnmD_direction_congr_ae hk0 hk1 (isBeltramiCoeff_conjugateReflection hν)
      (cayleyBeltrami_nativeMirrorDirection σ hσ hs μ))]
  exact harmonicProjD_RnmD_nativeCayley_reflection ν μ z

/-- On the reflected image of the same actual source domain, the literal
projected native-direction pairing is the conjugate original pairing. -/
theorem harmonicProjD_RnmD_nativeMirrorDirection_pairing
    {Γ Γσ : Subgroup Deck} (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (ν : Ball Γ) (μ η : Space Γ) (S : Set ℂ) :
    (∫ z in wD (conjugateReflection (nativeCayleyCoefficient ν)) '' (conj '' S),
      harmonicProjD
          (RnmD (cayleyBeltrami (nativeMirrorDirection σ hσ hs μ).val)
            (conjugateReflection (nativeCayleyCoefficient ν))) z *
        conj (harmonicProjD
          (RnmD (cayleyBeltrami (nativeMirrorDirection σ hσ hs η).val)
            (conjugateReflection (nativeCayleyCoefficient ν))) z) * rho z) =
      conj (∫ z in wD (nativeCayleyCoefficient ν) '' S,
        harmonicProjD (RnmD (cayleyBeltrami μ.val) (nativeCayleyCoefficient ν)) z *
          conj (harmonicProjD (RnmD (cayleyBeltrami η.val) (nativeCayleyCoefficient ν)) z) *
            rho z) := by
  obtain ⟨k, hk0, hk1, hν⟩ := nativeCayleyCoefficient_isBeltrami ν
  rw [harmonicProjD_direction_congr_ae
    (RnmD_direction_congr_ae hk0 hk1 (isBeltramiCoeff_conjugateReflection hν)
      (cayleyBeltrami_nativeMirrorDirection σ hσ hs μ)),
    harmonicProjD_direction_congr_ae
    (RnmD_direction_congr_ae hk0 hk1 (isBeltramiCoeff_conjugateReflection hν)
      (cayleyBeltrami_nativeMirrorDirection σ hσ hs η))]
  exact harmonicProjD_RnmD_conjugateReflection_pairing hk0 hk1 hν
    (cayleyBeltrami μ.val) (cayleyBeltrami η.val) S

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
