module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalBoundaryWords
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPeripheralGeodesics

/-! Unconditional original-geodesic consumers of the literal annular boundary words. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Pointwise

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian Surfaces

/-- The same literal three boundary classes give their original lower bound
without assuming the boundary-word geometry. -/
theorem annularOriginalBoundaryWordClass_three_le (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    3 ≤ Nat.card (FuchsianBoundaryHyperbolicCyclicConjugacyClasses P.asFuchsianDisc) :=
  annularBoundaryWordClass_three_le E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)

/-- The whole native period of each actual original word is twice the
distance between its two unchanged original mirrors. -/
theorem annularPeripheralMatrix_translationLength_eq (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
    hTranslationLength (hSLIsometry (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i)) =
      2 * (S (annularBoundaryGapLeftMirror i)).lineDist (S (annularBoundaryGapRightMirror i)) := by
  let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
  obtain ⟨h01, h02, h12⟩ := annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  have hl := annularPeripheralMatrix_type_length E r x hE hr
    (2 * (S 0).lineDist (S 1)) (2 * (S 1).lineDist (S 2)) (2 * (S 0).lineDist (S 2))
    h01 h02 h12
    (by change (S 0).lineDist (S 1) = (2 * (S 0).lineDist (S 1)) / 2; ring)
    (by change (S 0).lineDist (S 2) = (2 * (S 0).lineDist (S 2)) / 2; ring)
    (by change (S 1).lineDist (S 2) = (2 * (S 1).lineDist (S 2)) / 2; ring) i
  have he := hl.2
  fin_cases i
  · change hTranslationLength _ = 2 * (S 0).lineDist (S 1) at he
    change hTranslationLength _ = 2 * (S 1).lineDist (S 0)
    rw [(S 1).lineDist_comm (S 0)]
    exact he
  · exact he
  · change hTranslationLength _ = 2 * (S 1).lineDist (S 2) at he
    change hTranslationLength _ = 2 * (S 2).lineDist (S 1)
    rw [(S 2).lineDist_comm (S 1)]
    exact he

/-- Every literal original word has its actual whole-period simple closed
geodesic in the same original quotient, with length twice the mirror distance.
No boundary-recognition or area certificate is an input. -/
theorem annularDiscPeripheralWord_original_geodesic (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
    let A := annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i
    let g := annularDiscPeripheralWord E r x hE hr hin hout i
    let X := threeBoundaryQuotientModel P
      (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
    ∃ hA : realSLMobius A ≠ 1, ∃ ht : 4 < (Matrix.trace A.val) ^ 2,
      ∃ M : FuchsianAxisModel P.asFuchsianDisc g.val,
      ∃ q : OriginalClosedGeodesic X,
        cayleyMobius.val ''
          (halfPlaneBoundaryPoint '' (hHyperbolicAxis A hA ht).carrier) = M.carrier ∧
        LiZhongQC.Covers X.halfPlaneCover A q.toLoop ∧
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient P.domain) ∧
        q.length = ENNReal.ofReal
          (2 * (S (annularBoundaryGapLeftMirror i)).lineDist
            (S (annularBoundaryGapRightMirror i))) ∧
        range q.curve = mobiusDomainProjection P.domain ''
          (P.finiteCoordinate.symm '' (halfPlaneToDisc '' (hHyperbolicAxis A hA ht).carrier)) := by
  obtain ⟨hA, ht, M, q, haxis, hcover, hinj, hlength, himage⟩ :=
    annularDiscPeripheralWord_original_simple_closed_geodesic E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout) i
      (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i)
      (annularPeripheralMatrix_disc E r x hE hr hin hout i)
  exact ⟨hA, ht, M, q, haxis, hcover, hinj,
    hlength.trans (congrArg ENNReal.ofReal
      (annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout i)), himage⟩

end LowDimensionalTopology.Geometry.Hyperbolic
