module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticTransverseCoordinatePatches
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.IntervalMeasureLocality

/-! Actual local Lebesgue pullbacks agree on overlapping natural-coordinate patches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas}
  {A : SingularFoliationAtlas R} {α : A.TransverseArc}

namespace QuadraticTransverseCoordinatePatch

abbrev interval (P : QuadraticTransverseCoordinatePatch (q := q) A α) : Set unitInterval :=
  Icc P.left P.right

abbrev neighborhood (P : QuadraticTransverseCoordinatePatch (q := q) A α) : Set unitInterval :=
  interior P.interval

abbrev height (P : QuadraticTransverseCoordinatePatch (q := q) A α) (t : unitInterval) : ℝ :=
  (P.chart (α.curve t)).im

def measure (P : QuadraticTransverseCoordinatePatch (q := q) A α) : Measure unitInterval :=
  compactRealCoordinateMeasure P.interval (fun t => P.height t.val)

theorem measure_finite (P : QuadraticTransverseCoordinatePatch (q := q) A α) :
    P.measure univ < ∞ := by
  apply compactRealCoordinateMeasure_finite isCompact_Icc
  · exact P.continuous.domRestrict
  · intro x y hxy
    apply Subtype.ext
    rcases P.monotone with hm | hm
    · exact hm.injOn x.property y.property hxy
    · exact hm.injOn x.property y.property hxy

theorem measure_singleton (P : QuadraticTransverseCoordinatePatch (q := q) A α) (t : unitInterval) :
    P.measure {t} = 0 := by
  apply compactRealCoordinateMeasure_singleton isCompact_Icc
  · exact P.continuous.domRestrict
  · intro x y hxy
    apply Subtype.ext
    rcases P.monotone with hm | hm
    · exact hm.injOn x.property y.property hxy
    · exact hm.injOn x.property y.property hxy

theorem measure_Icc (P : QuadraticTransverseCoordinatePatch (q := q) A α)
    (u v : unitInterval) (huv : u ≤ v) (hsub : Icc u v ⊆ P.interval) :
    P.measure (Icc u v) = ENNReal.ofReal |P.height v - P.height u| :=
  compactRealCoordinateMeasure_Icc P.height P.left P.right u v huv hsub P.continuous P.monotone

def subpatch (P : QuadraticTransverseCoordinatePatch (q := q) A α)
    (u v : unitInterval) (huv : u ≤ v) (hsub : Icc u v ⊆ P.interval) :
    QuadraticTransverseCoordinatePatch (q := q) A α :=
  { chart := P.chart
    natural := P.natural
    left := u
    right := v
    left_le_right := huv
    source := fun t ht => P.source t (hsub ht)
    monotone := P.monotone.imp (fun h => h.mono hsub) (fun h => h.mono hsub) }

/-- Local measures from any two genuine flat patches agree on their common open part. -/
theorem measure_overlap (P Q : QuadraticTransverseCoordinatePatch (q := q) A α) :
    P.measure.restrict (P.neighborhood ∩ Q.neighborhood) =
      Q.measure.restrict (P.neighborhood ∩ Q.neighborhood) := by
  apply measure_restrict_eq_of_local_subintervals
  intro t ht
  obtain ⟨W, hWo, htW, _, hW⟩ := quadraticNaturalLeafCharts_abs_difference P.natural Q.natural
    ⟨P.source t (interior_subset ht.1), Q.source t (interior_subset ht.2)⟩
  have hN : (P.neighborhood ∩ Q.neighborhood) ∩ α.curve ⁻¹' W ∈ 𝓝 t :=
    inter_mem ((isOpen_interior.inter isOpen_interior).mem_nhds ht)
      (α.curve.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds htW))
  obtain ⟨a, b, _, habN, habsub⟩ := exists_Icc_mem_subset_of_mem_nhds hN
  refine ⟨a, b, habN, fun x hx => (habsub hx).1, ?_, ?_⟩
  · exact (measure_mono (subset_univ _)).trans_lt P.measure_finite
  · intro u v huv hsub
    have hsubP : Icc u v ⊆ P.interval := fun x hx => interior_subset (habsub (hsub hx)).1.1
    have hsubQ : Icc u v ⊆ Q.interval := fun x hx => interior_subset (habsub (hsub hx)).1.2
    rw [P.measure_Icc u v huv hsubP, Q.measure_Icc u v huv hsubQ]
    exact congrArg ENNReal.ofReal (hW (α.curve u) (habsub (hsub ⟨le_rfl, huv⟩)).2
      (α.curve v) (habsub (hsub ⟨huv, le_rfl⟩)).2)

end QuadraticTransverseCoordinatePatch

/-- The prescribed closed interval values on every compact natural patch. -/
def HasQuadraticArcMeasureLaw (α : A.TransverseArc) (μ : Measure unitInterval) : Prop :=
  ∀ P : QuadraticTransverseCoordinatePatch (q := q) A α,
    μ P.interval = ENNReal.ofReal |P.height P.right - P.height P.left|

end LowDimensionalTopology.Geometry.Teichmuller
