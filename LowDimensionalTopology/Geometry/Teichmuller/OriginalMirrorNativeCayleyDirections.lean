module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorNativeDirections

/-!
# The actual native reflected directions in Cayley coordinates

The native semilinear reflection has the literal source conjugate Cayley
representative in every compatible direction. The original inverse-Cayley
derivative phase is retained, with no bound imposed on the direction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open LiZhongQC TakhtajanTeo GammaMeasurableBeltrami WeilPetersson

/-- Every native reflected direction has the same literal source Cayley reflection almost everywhere. -/
theorem cayleyBeltrami_nativeMirrorDirection
    {Γ Γσ : Subgroup Deck} (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (μ : GammaMeasurableBeltrami.Space Γ) :
    cayleyBeltrami (nativeMirrorDirection σ hσ hs μ).val =ᵐ[volume.restrict unitDisc]
      conjugateReflection (cayleyBeltrami μ.val) := by
  have hplane : planeRepresentative (nativeMirrorDirection σ hσ hs μ).val
      =ᵐ[volume.restrict upperHalf]
        fun z : ℂ => conj (planeRepresentative μ.val (-conj z)) := by
    apply ae_plane_iff.mpr
    filter_upwards [nativeMirrorAmbient_coe_ae σ hσ μ.val] with τ hτ
    rw [planeRepresentative_coe, ← hσ τ, planeRepresentative_coe]
    exact hτ
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  have hcoeff := s23_c2_ae_pullback hI s35a_x_isConformalOnto_cayleyInv.2.2.subset hplane
  have hraw (b : Ambient) {u : ℂ} (hu : u ∈ unitDisc) :
      cayleyBeltrami b u = planeRepresentative b (cayleyInv u) *
        (conj (deriv cayleyInv u) / deriv cayleyInv u) := by
    have hi : cayleyInv = Hyperbolic.inverseCayleyFormula := by
      funext z
      simp only [cayleyInv, Hyperbolic.inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
    have hd : deriv cayleyInv u = WeightedQuadraticBergman.inverseCayleyDerivative u := by
      rw [hi]
      simpa only [Complex.UnitDisc.coe_mk, WeightedQuadraticBergman.inverseCayleyDerivative] using
        (Hyperbolic.hasDerivAt_inverseCayleyFormula
          (Complex.UnitDisc.mk u (mem_ball_zero_iff.mp hu))).deriv
    rw [cayleyBeltrami, hd, hi]
    congr 1
  filter_upwards [hcoeff, ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
  have hwc : conj w ∈ unitDisc := by
    simpa only [unitDisc, mem_ball_zero_iff, Complex.norm_conj] using hwD
  rw [hraw (nativeMirrorDirection σ hσ hs μ).val hwD, conjugateReflection, hraw μ.val hwc]
  rw [hw]
  exact rawCayley_fixedReflection (planeRepresentative μ.val) hwD

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
