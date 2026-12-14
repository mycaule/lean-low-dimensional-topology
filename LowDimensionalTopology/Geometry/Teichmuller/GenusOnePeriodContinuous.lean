module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodBeltramiDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.RealizedBeltrami

/-!
# Continuity of the actual marked-torus period family

The genuine finite marking coefficients lie in a fixed complex line of the
original source-atlas Banach space. Their explicit scalar is continuous on the
upper half-plane. The existing realized-coefficient projection then proves
continuity in the original coinduced Teichmüller topology.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- Every actual finite period marking has this coefficient in the fixed
original source-atlas Banach space. -/
theorem normalizedMarkedFamily_beltramiCoefficient (τ₀ σ : ℍ) :
    (normalizedMarkedFamily τ₀ σ).beltramiCoefficient =
      (affineBeltrami τ₀ ((σ : ℂ) - (τ₀ : ℂ)) / tangentBeltrami τ₀) •
        periodTangentBeltrami τ₀ := by
  change BeltramiDifferential.ofTensor
    ((periodMarking τ₀ σ).beltrami (periodMarking_spec τ₀ σ).1) =
      (affineBeltrami τ₀ ((σ : ℂ) - (τ₀ : ℂ)) / tangentBeltrami τ₀) •
        periodTangentBeltrami τ₀
  apply BeltramiDifferential.toTensor_injective
  have hT : BeltramiDifferential.toTensor
      ((affineBeltrami τ₀ ((σ : ℂ) - (τ₀ : ℂ)) / tangentBeltrami τ₀) •
        periodTangentBeltrami τ₀) =
      (affineBeltrami τ₀ ((σ : ℂ) - (τ₀ : ℂ)) / tangentBeltrami τ₀) •
        BeltramiDifferential.toTensor (periodTangentBeltrami τ₀) := by
    apply BeltramiDifferential.ext
    intro e w
    rfl
  rw [BeltramiDifferential.toTensor_ofTensor, hT]
  apply torusCoverBeltramiValue_injective τ₀
  funext z
  rw [torusCoverBeltramiValue_smul, torusCoverBeltramiValue_periodMarking,
    torusCoverBeltramiValue_periodTangentBeltrami]
  exact (div_mul_cancel₀ _
    (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (periodGap_ne_zero τ₀))).symm

/-- The genuine finite marking coefficients vary continuously in the original
uniform-norm Banach space. -/
theorem continuous_normalizedMarkedFamily_beltramiCoefficient (τ₀ : ℍ) :
    Continuous (fun σ : ℍ => (normalizedMarkedFamily τ₀ σ).beltramiCoefficient) := by
  have hden (σ : ℍ) : periodGap τ₀ + ((σ : ℂ) - (τ₀ : ℂ)) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [periodGap, Complex.add_im, Complex.sub_im, Complex.conj_im,
      UpperHalfPlane.coe_im, Complex.zero_im] at hi
    linarith [τ₀.im_pos, σ.im_pos]
  have hs : Continuous (fun σ : ℍ =>
      affineBeltrami τ₀ ((σ : ℂ) - (τ₀ : ℂ)) / tangentBeltrami τ₀) := by
    simpa only [affineBeltrami_eq, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply] using
      (((UpperHalfPlane.continuous_coe.sub continuous_const).neg).div
        (continuous_const.add (UpperHalfPlane.continuous_coe.sub continuous_const))
        hden).div_const (tangentBeltrami τ₀)
  have heq : (fun σ : ℍ => (normalizedMarkedFamily τ₀ σ).beltramiCoefficient) =
      fun σ : ℍ => (affineBeltrami τ₀ ((σ : ℂ) - (τ₀ : ℂ)) / tangentBeltrami τ₀) •
        (periodTangentBeltrami τ₀ : BeltramiDifferential.BanachSpace
          (normalizedClosedTorus τ₀).toRiemannAtlas) :=
    funext (normalizedMarkedFamily_beltramiCoefficient τ₀)
  rw [heq]
  exact hs.smul continuous_const

/-- The actual normalized period family is continuous for the existing
realized-coefficient coinduced topology of the original marked quotient. -/
theorem continuous_normalizedFamilyPoint (τ₀ : ℍ) :
    Continuous (normalizedFamilyPoint τ₀) := by
  have hcoeff : Continuous (fun σ : ℍ =>
      RealizedBeltramiCoefficients.ofMarked (normalizedMarkedFamily τ₀ σ)) :=
    (continuous_normalizedMarkedFamily_beltramiCoefficient τ₀).subtype_mk _
  have h := RealizedBeltramiCoefficients.continuous_beta.comp hcoeff
  change Continuous (fun σ : ℍ => TeichmullerSpace.mk (normalizedMarkedFamily τ₀ σ))
  simpa only [Function.comp_def, RealizedBeltramiCoefficients.beta_ofMarked] using h

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
