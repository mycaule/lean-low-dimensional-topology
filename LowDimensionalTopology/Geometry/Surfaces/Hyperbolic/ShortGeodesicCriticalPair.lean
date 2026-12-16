module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SharpShortOriginalClosedGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortGeodesicCriticalTraces

/-!
# The critical pair and the sharp original short-geodesic cutoff

The existing ideal-quadrilateral group supplies two genuine original closed
geodesics on its same whole-disc quotient. Their original complete-period BV
lengths equal the critical constant, and their actual period circles are
injective. Their distinct images meet at the projection of `I`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Fuchsian

open Hyperbolic Mobius Surfaces DiscreteGroups

/-- The full original BV length retains the displayed side matrix's period. -/
theorem torusCritical_original_length_eq (b : Bool)
    (q : OriginalClosedGeodesic torusCriticalModel)
    (hcov : LiZhongQC.Covers torusCriticalModel.halfPlaneCover (torusPairSL b) q.toLoop) :
    q.length.toReal = shortClosedGeodesicCutoff := by
  let := torusExampleData.nativeAction
  let := torusCriticalSurface.toRiemannAtlas.toChartedSpace
  have hdeck (z : ℍ) : torusCriticalModel.halfPlaneCover (torusPairSL b • z) =
      torusCriticalModel.halfPlaneCover z := by
    apply Eq.symm
    apply (torusCritical_cover_eq_iff z (torusPairSL b • z)).mpr
    exact ⟨torusExamplePairElement b,
      torusExampleData.nativeAction_realSL (torusExamplePairElement b) (torusPairSL b) rfl z⟩
  obtain ⟨Γ, hΓ, hp⟩ := torusCriticalModel.exists_halfPlaneCover_uniformization
  have ht : 4 < (Matrix.trace (torusPairSL b).val) ^ 2 := by
    rw [torusPairSL_trace_squared]
    norm_num
  rw [q.length_eq_translationLength_of_covers hp (torusPairSL b)
    ((hΓ (torusPairSL b)).mpr hdeck) ht hcov,
    torusPair_translationLength_eq_shortCutoff,
    ENNReal.toReal_ofReal shortClosedGeodesicCutoff_pos.le]

end LowDimensionalTopology.Geometry.Fuchsian

namespace LowDimensionalTopology.Geometry.Surfaces

open Fuchsian

/-- Two distinct intersecting simple original geodesics on one whole quotient,
with exactly the original critical lengths and the original period circles. -/
theorem shortGeodesicCriticalPair :
    ∃ (X : Type) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      ∃ (R : RiemannSurface X) (M : HyperbolicSurfaceModel R)
        (q r : OriginalClosedGeodesic M),
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
        Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
        Set.range q.curve ≠ Set.range r.curve ∧
        ¬ Disjoint (Set.range q.curve) (Set.range r.curve) ∧
        q.length.toReal = shortClosedGeodesicCutoff ∧
        r.length.toReal = shortClosedGeodesicCutoff := by
  obtain ⟨q, hqcov, hqinj, hqtrace⟩ := torusCritical_original_geodesic_exists false
  obtain ⟨r, hrcov, hrinj, hrtrace⟩ := torusCritical_original_geodesic_exists true
  refine ⟨MobiusDomainQuotient torusExampleData.cayleyData.domain, inferInstance,
    torusCriticalSurface, torusCriticalModel, q, r, hqinj, hrinj, ?_, ?_,
    torusCritical_original_length_eq false q hqcov,
    torusCritical_original_length_eq true r hrcov⟩
  · rw [hqtrace, hrtrace]
    exact torusCritical_axis_images_ne
  · rw [hqtrace, hrtrace]
    apply Set.not_disjoint_iff.mpr
    refine ⟨torusCriticalModel.halfPlaneCover UpperHalfPlane.I, ?_, ?_⟩
    · exact mem_image_of_mem _ (torusCritical_center_mem_axis false)
    · exact mem_image_of_mem _ (torusCritical_center_mem_axis true)

/-- The strict cutoff is the largest universal one, conditional on
the independently geometric fixed critical pair. -/
theorem isGreatest_shortClosedGeodesicCutoff_of_criticalPair :
    IsGreatest {δ : ℝ | 0 < δ ∧ IsUniversalSimpleGeodesicCutoff δ} shortClosedGeodesicCutoff := by
  refine ⟨⟨shortClosedGeodesicCutoff_pos, ?_⟩, ?_⟩
  · intro X t R M q r _hq _hr hneq hq hr
    exact (q.trace_eq_or_disjoint_of_length_lt_shortCutoff r hq hr).resolve_left hneq
  · intro δ hδ
    by_contra hle
    have hgt : shortClosedGeodesicCutoff < δ := lt_of_not_ge hle
    obtain ⟨X, t, h⟩ := shortGeodesicCriticalPair
    let : TopologicalSpace X := t
    obtain ⟨R, M, q, r, hq, hr, hneq, hcross, hql, hrl⟩ := h
    have hqδ : q.length.toReal < δ := by
      rw [hql]
      exact hgt
    have hrδ : r.length.toReal < δ := by
      rw [hrl]
      exact hgt
    exact hcross (hδ.2 X R M q r hq hr hneq hqδ hrδ)

/-- The critical constant is the largest universal strict cutoff for the
unchanged simple original closed-geodesic contract. -/
theorem isGreatest_shortClosedGeodesicCutoff :
    IsGreatest {δ : ℝ | 0 < δ ∧ IsUniversalSimpleGeodesicCutoff δ} shortClosedGeodesicCutoff :=
  isGreatest_shortClosedGeodesicCutoff_of_criticalPair

end LowDimensionalTopology.Geometry.Surfaces
