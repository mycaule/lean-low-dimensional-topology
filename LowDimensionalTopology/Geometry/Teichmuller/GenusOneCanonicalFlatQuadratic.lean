module

public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.NormalizedTorusDzDescent
public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneFlatHarmonicJoin

/-!
# The canonical unit-area flat quadratic on the original torus

The proved differential descent supplies the existing original-atlas quadratic,
its positive unit-area line element, and the actual period-direction harmonic
relation without a differential-descent premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- The original-atlas tensor `c dz²`, using the proved plane-differential descent. -/
def canonicalFlatQuadratic (τ : ℍ) (c : ℂ) :
    HolomorphicQuadraticDifferential (normalizedTorusModel τ).surface.toRiemannAtlas :=
  descendedFlatQuadratic τ (normalizedTorusDzDescent τ) c

/-- The cover density of the canonical original-atlas unit-area quadratic. -/
def canonicalFlatCoverDensity (τ : ℍ) (z : ℂ) : ℝ :=
  descendedFlatCoverDensity τ (normalizedTorusDzDescent τ) z

/-- The canonical original quadratic pulls back to the literal constant `c`. -/
theorem canonicalFlatQuadratic_cover (τ : ℍ) (c : ℂ) :
    letI := (normalizedTorusModel τ).surface.toRiemannAtlas.toChartedSpace
    ∀ (x : ComplexTorusCarrier) (z : ℂ),
      (normalizedTorusModel τ).projection z ∈ (chartAt ℂ x).source →
      (canonicalFlatQuadratic τ c : ComplexTorusCarrier → ℂ → ℂ) x
          ((chartAt ℂ x) ((normalizedTorusModel τ).projection z)) *
        deriv ((chartAt ℂ x) ∘ (normalizedTorusModel τ).projection) z ^ 2 = c :=
  descendedFlatQuadratic_cover τ (normalizedTorusDzDescent τ) c

/-- The actual pulled-back density is the normalized positive flat density. -/
theorem canonicalFlatCoverDensity_eq (τ : ℍ) (z : ℂ) :
    canonicalFlatCoverDensity τ z = τ.im⁻¹ :=
  descendedFlatCoverDensity_eq τ (normalizedTorusDzDescent τ) z

/-- The actual original-atlas unit-area quadratic is everywhere nondegenerate,
has the stated flat cover line element, and has literal period-domain area one. -/
theorem canonicalUnitFlatQuadratic_source (τ : ℍ) :
    letI := (normalizedTorusModel τ).surface.toRiemannAtlas.toChartedSpace
    0 < normalizedTorusFlatDensity τ ∧
      (∀ (x : ComplexTorusCarrier) (w v : ℂ),
        w ∈ (chartAt ℂ x).target → v ≠ 0 →
        0 < ‖(canonicalFlatQuadratic τ ((τ.im⁻¹ : ℝ) : ℂ) :
          ComplexTorusCarrier → ℂ → ℂ) x w‖ * ‖v‖ ^ 2) ∧
      (∀ (x : ComplexTorusCarrier) (z v : ℂ),
        (normalizedTorusModel τ).projection z ∈ (chartAt ℂ x).source →
        ‖(canonicalFlatQuadratic τ ((τ.im⁻¹ : ℝ) : ℂ) :
          ComplexTorusCarrier → ℂ → ℂ) x
            ((chartAt ℂ x) ((normalizedTorusModel τ).projection z))‖ *
          ‖deriv ((chartAt ℂ x) ∘ (normalizedTorusModel τ).projection) z * v‖ ^ 2 =
            normalizedTorusFlatDensity τ ^ 2 * ‖v‖ ^ 2) ∧
      (∫ z in normalizedTorusFlatDomain τ, canonicalFlatCoverDensity τ z
        ∂(volume : Measure ℂ)) = 1 := by
  let := (normalizedTorusModel τ).surface.toRiemannAtlas.toChartedSpace
  have h := descendedUnitFlatQuadratic_source τ (normalizedTorusDzDescent τ)
  exact ⟨h.1, descendedUnitFlatQuadratic_lineElement_pos τ (normalizedTorusDzDescent τ),
    h.2.1, h.2.2⟩

/-- The actual period-direction tensor has a genuine global harmonic quadratic
in the original torus atlas, with the original unit-area cover density. -/
theorem periodTangentBeltrami_canonicalQuadratic_coverRelation (τ : ℍ) (u : ℂ) :
    letI := (normalizedTorusModel τ).surface.toRiemannAtlas.toChartedSpace
    ∃ q : HolomorphicQuadraticDifferential
        (normalizedTorusModel τ).surface.toRiemannAtlas,
      ∀ z : ℂ,
        torusCoverBeltramiValue τ
          (BeltramiDifferential.toTensor (u • periodTangentBeltrami τ)) z =
          conj ((q : ComplexTorusCarrier → ℂ → ℂ)
            ((normalizedTorusModel τ).projection z)
            ((chartAt ℂ ((normalizedTorusModel τ).projection z))
              ((normalizedTorusModel τ).projection z)) *
            deriv ((chartAt ℂ ((normalizedTorusModel τ).projection z)) ∘
              (normalizedTorusModel τ).projection) z ^ 2) /
            ((canonicalFlatCoverDensity τ z : ℝ) : ℂ) :=
  periodTangentBeltrami_descendedQuadratic_coverRelation τ (normalizedTorusDzDescent τ) u

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
