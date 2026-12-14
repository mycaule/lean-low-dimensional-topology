module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalDiscHarmonicReflection
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reflection of the actual source harmonic pairing on its transported domain

The original normalized solution and both actual projected directions are
reflected together with the integration domain. The formula retains that
domain literally and also respects the totalized nonintegrable case.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open LiZhongQC TakhtajanTeo

/-- The actual normalized reflected solution carries the reflected image of the same set. -/
theorem wD_conjugateReflection_image {κ : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k) (S : Set ℂ) :
    wD (conjugateReflection κ) '' (conj '' S) = conj '' (wD κ '' S) := by
  rw [Set.image_image, Set.image_image]
  apply congrArg (fun f : ℂ → ℂ => f '' S)
  funext z
  rw [wD_conjugateReflection hk0 hk1 hκ]
  simp only [conjugateReflection, Complex.conj_conj]

/-- Reflection conjugates the original source pairing on the same transported domain. -/
theorem harmonicProjD_RnmD_conjugateReflection_pairing {κ : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k)
    (μ η : ℂ → ℂ) (S : Set ℂ) :
    (∫ z in wD (conjugateReflection κ) '' (conj '' S),
      harmonicProjD (RnmD (conjugateReflection μ) (conjugateReflection κ)) z *
        conj (harmonicProjD (RnmD (conjugateReflection η) (conjugateReflection κ)) z) *
        rho z) =
      conj (∫ z in wD κ '' S,
        harmonicProjD (RnmD μ κ) z * conj (harmonicProjD (RnmD η κ) z) * rho z) := by
  rw [wD_conjugateReflection_image hk0 hk1 hκ S,
    gzE_conj_measurePreserving.setIntegral_image_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding]
  calc
    _ = ∫ z in wD κ '' S,
        conj (harmonicProjD (RnmD μ κ) z * conj (harmonicProjD (RnmD η κ) z) * rho z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [harmonicProjD_RnmD_conjugateReflection hk0 hk1 hκ μ z,
        harmonicProjD_RnmD_conjugateReflection hk0 hk1 hκ η z]
      simp only [rho, Complex.norm_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    _ = _ := integral_conj

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
