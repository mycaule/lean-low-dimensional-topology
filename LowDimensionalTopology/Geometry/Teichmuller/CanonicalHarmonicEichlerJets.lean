module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerSpatialJets
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicFirstJets

/-! # The canonical harmonic Eichler jets on each original closed surface -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
open Surfaces QuadraticBergman LiZhongQC

universe u

/-- The actual normalized symmetric family has the normalized holomorphic
primitive and all three full real Fréchet jets in the original contract. -/
theorem canonicalHarmonicEichlerJets :
    ∀ (X : Type u) [TopologicalSpace X] (R : ClosedRiemannSurface X)
      (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (p : ℍ → X),
      (letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p) →
      ∀ q : HolomorphicQuadraticDifferential R.toRiemannAtlas,
      ∃ ψ : ℂ → ℂ,
        DifferentiableOn ℂ ψ upperHalf ∧
        (∀ z ∈ upperHalf, deriv (deriv (deriv ψ)) z = uniformizedQuadratic R p q z) ∧
        ContinuousOn ψ {z : ℂ | 0 ≤ z.im} ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧
        Tendsto (fun z : ℍ => ψ z / (z : ℂ) ^ 2)
          (Filter.comap (fun z : ℍ => (z : ℂ)) (Filter.cocompact ℂ)) (𝓝 0) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, ‖t‖ < ε →
          ContDiffOn ℝ 1 (canonicalFamily R p q t) upperHalf) ∧
        ∀ z : ℍ,
          HasFDerivAt (fun t : ℂ => canonicalFamily R p q t z)
            (eichlerPointJet ψ z) 0 ∧
          HasFDerivAt (fun t : ℂ => dz (canonicalFamily R p q t) z)
            (eichlerDzJet ψ z) 0 ∧
          HasFDerivAt (fun t : ℂ => dzbar (canonicalFamily R p q t) z)
            (ContinuousLinearMap.mul ℝ ℂ (harmonicPlane R p q z)) 0 := by
  intro X inst R Γ p hp q
  refine ⟨canonicalEichlerPrimitive R p q,
    canonicalEichlerPrimitive_holomorphic R p hp q,
    fun z hz => canonicalEichlerPrimitive_third_derivative R p hp q hz,
    (canonicalEichlerPrimitive_continuous R p hp q).continuousOn,
    canonicalEichlerPrimitive_zero R p hp q,
    canonicalEichlerPrimitive_one R p hp q,
    canonicalEichlerPrimitive_infty R p hp q,
    canonicalFamily_spatial_contDiff_one R p hp q, ?_⟩
  intro z
  exact ⟨canonicalFamily_eichlerPointJet R p hp q z,
    canonicalFamily_eichlerDzJet R p hp q z,
    canonicalFamily_eichlerDzbarJet R p hp q z⟩

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
