module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyDiscNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicCayleyIdentification

/-! # Disc normalization for the actual pointwise harmonic coefficient -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami WeilPetersson

/-- Changing the original coefficient on a null set changes its Cayley
transport only on a null set in the disc. -/
theorem nativeCayleyCoefficient_eq_cayleyBeltrami_of_ae {Γ : Subgroup Deck}
    (ν : Ball Γ) (μ : ℍ → ℂ) (hμ : (ν.val.val : ℍ → ℂ) =ᵐ[flatArea] μ) :
    nativeCayleyCoefficient ν =ᵐ[volume.restrict LiZhongQC.unitDisc] cayleyBeltrami μ := by
  have hplane : SourceKernel.upperExtension ν.val.val =ᵐ[volume.restrict LiZhongQC.upperHalf]
      SourceKernel.upperExtension μ := by
    apply ae_plane_iff.mpr
    filter_upwards [ae_hyperbolic_iff.mpr hμ] with z hz
    simp [SourceKernel.upperExtension, z.im_pos, hz]
  have hI : LiZhongQC.IsKQC LiZhongQC.cayleyInv LiZhongQC.unitDisc 1 :=
    LiZhongQC.isKQC_one_of_conformal isOpen_ball LiZhongQC.s35a_x_isConformalOnto_cayleyInv
  filter_upwards [LiZhongQC.s23_c2_ae_pullback hI
    LiZhongQC.s35a_x_isConformalOnto_cayleyInv.2.2.subset hplane,
    ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
  have hInv : LiZhongQC.cayleyInv w = Hyperbolic.inverseCayleyFormula w := by
    simp only [LiZhongQC.cayleyInv, Hyperbolic.inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
  rw [hInv] at hw
  rw [nativeCayleyCoefficient_eq_cayleyBeltrami ν hwD]
  exact congrArg (fun c : ℂ => c *
    (conj (WeightedQuadraticBergman.inverseCayleyDerivative w) /
      WeightedQuadraticBergman.inverseCayleyDerivative w)) hw

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces GammaMeasurableBeltrami WeilPetersson NormalizedCoefficientTransport

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

/-- The original subunit harmonic class and its exact pointwise harmonic disc
coefficient have the source normalization bridge with no representative premise. -/
theorem cayley_harmonic_source_normalization
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (hq : ‖ofQuadratic R p hp q‖ < 1) :
    let ν : Ball Γ := ⟨ofQuadratic R p hp q, mem_ball_zero_iff.mpr hq⟩
    TakhtajanTeo.IsHarmonicD (cayleyBeltrami (coefficient R p q)) ∧
      ∃ A : ℂ → ℂ, LiZhongQC.IsConformalOnto A LiZhongQC.unitDisc LiZhongQC.unitDisc ∧
        ∀ w ∈ LiZhongQC.unitDisc,
          TakhtajanTeo.wD (cayleyBeltrami (coefficient R p q)) w = A (nativeCayleyMap ν w) := by
  let ν : Ball Γ := ⟨ofQuadratic R p hp q, mem_ball_zero_iff.mpr hq⟩
  refine ⟨isHarmonicD_cayleyBeltrami_coefficient R p hp q, ?_⟩
  apply nativeCayleyMap_source_normalization_of_ae ν (cayleyBeltrami (coefficient R p q))
  apply nativeCayleyCoefficient_eq_cayleyBeltrami_of_ae ν (coefficient R p q)
  exact ae_hyperbolic_iff.mp (ofQuadratic_coe_ae R p hp q)

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami
