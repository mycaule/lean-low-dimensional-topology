module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneCanonicalPeriodGeometry
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneCanonicalFlatQuadratic

/-!
# The global quadratic of an actual native genus-one tangent representative

The same original period differential selects a genuine holomorphic quadratic
in the original torus atlas. Its harmonic relation uses the actual native
Beltrami representative and the canonical unit-area flat density.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane Manifold ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- The specified original-atlas quadratic of an actual native tangent vector. -/
def canonicalPeriodHarmonicQuadratic (τ₀ τ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    TangentSpace 𝓘(ℂ, ℂ)
        (normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))) →
      HolomorphicQuadraticDifferential (normalizedTorusModel τ).surface.toRiemannAtlas :=
  fun v => canonicalFlatQuadratic τ (flatHarmonicQuadraticCoverCoefficient τ
    (canonicalPeriodTangentCoordinateEquiv τ₀
      (normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))) v))

/-- The actual native representative is harmonic for its specified global
quadratic and the original unit-area flat metric, with both original bridges proved. -/
theorem canonicalPeriodBeltramiRepresentative_harmonic (τ₀ τ : ℍ) :
    letI := canonicalPeriodChartedSpace τ₀
    letI := (normalizedTorusModel τ).surface.toRiemannAtlas.toChartedSpace
    ∀ v : TangentSpace 𝓘(ℂ, ℂ)
        (normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))),
      ∀ z : ℂ,
        torusCoverBeltramiValue τ
          (BeltramiDifferential.toTensor (canonicalPeriodBeltramiRepresentative τ₀ τ v)) z =
          conj ((canonicalPeriodHarmonicQuadratic τ₀ τ v :
            ComplexTorusCarrier → ℂ → ℂ)
            ((normalizedTorusModel τ).projection z)
            ((chartAt ℂ ((normalizedTorusModel τ).projection z))
              ((normalizedTorusModel τ).projection z)) *
            deriv ((chartAt ℂ ((normalizedTorusModel τ).projection z)) ∘
              (normalizedTorusModel τ).projection) z ^ 2) /
            ((canonicalFlatCoverDensity τ z : ℝ) : ℂ) := by
  let := canonicalPeriodChartedSpace τ₀
  let := (normalizedTorusModel τ).surface.toRiemannAtlas.toChartedSpace
  intro v z
  let u := canonicalPeriodTangentCoordinateEquiv τ₀
    (normalizedFamilyPoint τ₀ (nearbyPeriod τ (0 : ℂ))) v
  change torusCoverBeltramiValue τ
      (BeltramiDifferential.toTensor (u • periodTangentBeltrami τ)) z =
    conj ((canonicalFlatQuadratic τ (flatHarmonicQuadraticCoverCoefficient τ u) :
      ComplexTorusCarrier → ℂ → ℂ)
      ((normalizedTorusModel τ).projection z)
      ((chartAt ℂ ((normalizedTorusModel τ).projection z))
        ((normalizedTorusModel τ).projection z)) *
      deriv ((chartAt ℂ ((normalizedTorusModel τ).projection z)) ∘
        (normalizedTorusModel τ).projection) z ^ 2) /
      ((canonicalFlatCoverDensity τ z : ℝ) : ℂ)
  have hq := canonicalFlatQuadratic_cover τ (flatHarmonicQuadraticCoverCoefficient τ u)
    ((normalizedTorusModel τ).projection z) z
    (mem_chart_source ℂ ((normalizedTorusModel τ).projection z))
  rw [hq, canonicalFlatCoverDensity_eq, ← normalizedTorusFlatDensity_sq]
  exact torusCover_periodTangentBeltrami_flatHarmonic τ u z

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
