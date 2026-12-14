module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerJets
public import LowDimensionalTopology.Geometry.Teichmuller.HarmonicHyperbolicDensityVariation

/-!
# Vanishing first variation of the canonical transported hyperbolic density

The proved canonical harmonic jets give the full real Fréchet derivative and
both complex coordinate derivatives of the actual transported density.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)

/-- The actual transported density has zero real Fréchet derivative in the full complex parameter. -/
theorem hasFDerivAt_transportedHyperbolicDensity_zero_of_canonicalJets
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    HasFDerivAt (fun t : ℂ => transportedHyperbolicDensity R p q t z)
      (0 : ℂ →L[ℝ] ℝ) 0 := by
  exact hasFDerivAt_transportedHyperbolicDensity_zero R p
    canonicalHarmonicEichlerJets.{u} hp q z

/-- Both Wirtinger derivatives of the same canonical transported density vanish. -/
theorem wirtinger_transportedHyperbolicDensity_zero_of_canonicalJets
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (z : ℍ) :
    dz (fun t : ℂ => (transportedHyperbolicDensity R p q t z : ℂ)) 0 = 0 ∧
      dzbar (fun t : ℂ => (transportedHyperbolicDensity R p q t z : ℂ)) 0 = 0 := by
  exact wirtinger_transportedHyperbolicDensity_zero R p
    canonicalHarmonicEichlerJets.{u} hp q z

/-- Every actual harmonic coordinate and its conjugate have zero density first partial derivative. -/
theorem coordinate_wirtinger_density_zero_of_canonicalJets
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {n : ℕ} (q : Fin n → HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (j : Fin n) (z : ℍ) :
    dz (fun a : ℂ => (coordinateDensity R p q (Pi.single j a) z : ℂ)) 0 = 0 ∧
      dzbar (fun a : ℂ => (coordinateDensity R p q (Pi.single j a) z : ℂ)) 0 = 0 := by
  exact coordinate_wirtinger_density_zero R p canonicalHarmonicEichlerJets.{u} hp q j z

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
