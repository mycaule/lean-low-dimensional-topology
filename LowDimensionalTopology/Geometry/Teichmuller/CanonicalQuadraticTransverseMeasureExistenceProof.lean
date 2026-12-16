module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticArcMeasureHolonomy
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticArcMeasureSupport
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.AffineIntervalParameters
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticFoliation

/-!
# Canonical transverse measures of the actual differential

Every actual transverse arc retains its original interval parameter. Its local
Lebesgue pullbacks glue to a unique finite atomless measure with full support.
Embedded changes of parameter, closed subarcs, and genuine leafwise transverse
isotopies preserve those same measures. Applying the result to `-q` gives the
vertical transverse measure on the unchanged original surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas} {A : SingularFoliationAtlas R}

/-- The actual invariant measure associated with any aligned raw foliation atlas. -/
def canonicalQuadraticTransverseInvariantMeasure (hA : IsHorizontalFoliationAtlasOf R q A) :
    TransverseInvariantMeasure A where
  measure := canonicalQuadraticArcMeasure (q := q)
  finite := canonicalQuadraticArcMeasure_finite hA
  reparametrize := by
    intro α β ρ hcurve
    have heq := canonicalQuadraticArcMeasure_map_embedding hA α β
      ⟨ρ, ρ.continuous⟩ ρ.injective hcurve
    have hrange : range (ρ : unitInterval → unitInterval) = univ := range_eq_univ.mpr ρ.surjective
    simpa only [ContinuousMap.coe_mk, hrange, Measure.restrict_univ] using heq
  subarc := by
    intro α β a b hab σ hσ hcurve
    have heq := canonicalQuadraticArcMeasure_map_embedding hA α β σ
      (affineIntervalParameter_strictMono a b hab σ hσ).injective hcurve
    rw [affineIntervalParameter_range a b hab σ hσ] at heq
    exact heq
  holonomy := canonicalQuadraticArcMeasure_holonomy hA

theorem canonicalQuadraticTransverseInvariantMeasure_canonical
    (hA : IsHorizontalFoliationAtlasOf R q A) :
    HasCanonicalQuadraticTransverseMeasure R q A (canonicalQuadraticTransverseInvariantMeasure hA) := by
  intro e he α a b hab hsource hmono
  exact canonicalQuadraticArcMeasure_law hA α ⟨e, he, a, b, hab, hsource, hmono⟩

theorem canonicalQuadraticTransverseInvariantMeasure_nondegenerate
    (hA : IsHorizontalFoliationAtlasOf R q A) :
    (⟨A, canonicalQuadraticTransverseInvariantMeasure hA⟩ : SingularMeasuredFoliation R).IsNondegenerate := by
  intro α
  exact ⟨canonicalQuadraticArcMeasure_singleton hA α, canonicalQuadraticArcMeasure_pos_open hA α⟩

/-- The complete original horizontal (and, at `-q`, vertical) transverse-measure statement. -/
theorem canonicalQuadraticTransverseMeasureExistence_proved (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    q ≠ 0 → ∀ A : SingularFoliationAtlas R, IsHorizontalFoliationAtlasOf R q A →
      ∃ μ : TransverseInvariantMeasure A,
        HasCanonicalQuadraticTransverseMeasure R q A μ ∧
          (⟨A, μ⟩ : SingularMeasuredFoliation R).IsNondegenerate := by
  intro _ A hA
  exact ⟨canonicalQuadraticTransverseInvariantMeasure hA,
    canonicalQuadraticTransverseInvariantMeasure_canonical hA,
    canonicalQuadraticTransverseInvariantMeasure_nondegenerate hA⟩

end LowDimensionalTopology.Geometry.Teichmuller
