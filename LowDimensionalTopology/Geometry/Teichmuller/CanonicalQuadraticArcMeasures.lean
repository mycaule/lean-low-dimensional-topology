module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticTransversePatchMeasures
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! Canonical finite atomless measures on every actual transverse arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas}
  {A : SingularFoliationAtlas R}

/-- The canonical measure is the compatible supremum of all actual local coordinate measures. -/
def canonicalQuadraticArcMeasure (α : A.TransverseArc) : Measure unitInterval :=
  localMeasureSupremum
    (fun P : QuadraticTransverseCoordinatePatch (q := q) A α => P.neighborhood)
    (fun P => P.measure)

theorem canonicalQuadraticArcMeasure_restrict (α : A.TransverseArc)
    (P : QuadraticTransverseCoordinatePatch (q := q) A α) :
    (canonicalQuadraticArcMeasure (q := q) α).restrict P.neighborhood = P.measure.restrict P.neighborhood :=
  localMeasureSupremum_restrict _ _ (fun _ => isOpen_interior.measurableSet)
    (fun P Q => P.measure_overlap Q) P

theorem canonicalQuadraticArcMeasure_singleton
    (hA : IsHorizontalFoliationAtlasOf R q A) (α : A.TransverseArc) (t : unitInterval) :
    canonicalQuadraticArcMeasure (q := q) α {t} = 0 := by
  obtain ⟨P, hP⟩ := exists_quadraticTransverseCoordinatePatch hA α t
  have ht : t ∈ P.neighborhood := mem_interior_iff_mem_nhds.mpr hP
  have heq := congrArg (fun μ : Measure unitInterval => μ {t}) (canonicalQuadraticArcMeasure_restrict α P)
  have hset : {t} ∩ P.neighborhood = {t} := inter_eq_left.mpr (singleton_subset_iff.mpr ht)
  rw [Measure.restrict_apply (measurableSet_singleton t),
    Measure.restrict_apply (measurableSet_singleton t), hset] at heq
  exact heq.trans (P.measure_singleton t)

theorem canonicalQuadraticArcMeasure_finite
    (hA : IsHorizontalFoliationAtlasOf R q A) (α : A.TransverseArc) :
    canonicalQuadraticArcMeasure (q := q) α univ < ∞ := by
  have : IsLocallyFiniteMeasure (canonicalQuadraticArcMeasure (q := q) α) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨P, hP⟩ := exists_quadraticTransverseCoordinatePatch hA α t
    have ht : t ∈ P.neighborhood := mem_interior_iff_mem_nhds.mpr hP
    refine ⟨P.neighborhood, isOpen_interior.mem_nhds ht, ?_⟩
    have heq := congrArg (fun μ : Measure unitInterval => μ univ) (canonicalQuadraticArcMeasure_restrict α P)
    simp only [Measure.restrict_apply_univ] at heq
    rw [heq]
    exact (measure_mono (subset_univ _)).trans_lt P.measure_finite
  have : IsFiniteMeasure (canonicalQuadraticArcMeasure (q := q) α) := inferInstance
  exact measure_lt_top _ _

/-- Every compact genuine flat patch has its prescribed interval value. -/
theorem canonicalQuadraticArcMeasure_law
    (hA : IsHorizontalFoliationAtlasOf R q A) (α : A.TransverseArc) :
    HasQuadraticArcMeasureLaw (q := q) α (canonicalQuadraticArcMeasure (q := q) α) := by
  intro P
  have hsub : Ioo P.left P.right ⊆ P.neighborhood :=
    isOpen_Ioo.subset_interior_iff.mpr Ioo_subset_Icc_self
  have hr := Measure.restrict_congr_mono hsub (canonicalQuadraticArcMeasure_restrict α P)
  have heq := congrArg (fun μ : Measure unitInterval => μ univ) hr
  simp only [Measure.restrict_apply_univ] at heq
  calc
    canonicalQuadraticArcMeasure (q := q) α P.interval =
        canonicalQuadraticArcMeasure (q := q) α (Ioo P.left P.right) :=
      (measure_congr (Ioo_ae_eq_Icc' (canonicalQuadraticArcMeasure_singleton hA α P.left)
        (canonicalQuadraticArcMeasure_singleton hA α P.right))).symm
    _ = P.measure (Ioo P.left P.right) := heq
    _ = P.measure P.interval := measure_congr (Ioo_ae_eq_Icc' (P.measure_singleton P.left)
        (P.measure_singleton P.right))
    _ = ENNReal.ofReal |P.height P.right - P.height P.left| :=
      P.measure_Icc P.left P.right P.left_le_right Subset.rfl

/-- The local interval law uniquely determines an actual measure on the whole original arc. -/
theorem quadraticArcMeasureLaw_unique
    (hA : IsHorizontalFoliationAtlasOf R q A) (α : A.TransverseArc)
    (μ ν : Measure unitInterval) (hμ : HasQuadraticArcMeasureLaw (q := q) α μ)
    (hν : HasQuadraticArcMeasureLaw (q := q) α ν) : μ = ν := by
  apply measure_eq_of_local_subintervals
  intro t
  obtain ⟨P, hP⟩ := exists_quadraticTransverseCoordinatePatch hA α t
  refine ⟨P.left, P.right, hP, ?_, ?_⟩
  · rw [hμ P]
    exact ENNReal.ofReal_lt_top
  · intro u v huv hsub
    exact (hμ (P.subpatch u v huv hsub)).trans (hν (P.subpatch u v huv hsub)).symm

end LowDimensionalTopology.Geometry.Teichmuller
