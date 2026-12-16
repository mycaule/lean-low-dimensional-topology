module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularGroupLift

/-! The complete original non-cuff period feeds every literal gap into
the actual annular pants chamber and its original simple-line predicate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriodData
open Surfaces Hyperbolic LowDimensionalTopology.Geometry.Fuchsian

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {D : OriginalFNRealization M inc} {a : EssentialSimpleFreeClass X}
    (P : OriginalFNNonCuffPeriodData D a)

def entryPoint (i : Fin P.n) : ℍ := P.period.clock (P.period.cuts i.castSucc)

def exitPoint (i : Fin P.n) : ℍ := P.period.clock (P.period.cuts i.succ)

theorem entryPoint_mem (i : Fin P.n) :
    P.entryPoint i ∈ (P.leftLine i).carrier ∧ P.entryPoint i ∈ P.line.carrier := by
  constructor
  · exact translated_imaginaryAxisParam_range _ ▸ P.period.crossing i.castSucc
  · exact P.clock_range ▸ mem_range_self _

theorem exitPoint_mem (i : Fin P.n) :
    P.exitPoint i ∈ (P.rightLine i).carrier ∧ P.exitPoint i ∈ P.line.carrier := by
  constructor
  · exact translated_imaginaryAxisParam_range _ ▸ P.period.crossing i.succ
  · exact P.clock_range ▸ mem_range_self _

theorem entryPoint_ne_exitPoint (i : Fin P.n) : P.entryPoint i ≠ P.exitPoint i :=
  P.period.geodesic.1.injective.ne
    (P.period.cuts.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne

theorem gap_distance (i : Fin P.n) :
    dist (P.entryPoint i) (P.exitPoint i) = P.period.cuts i.succ - P.period.cuts i.castSucc := by
  change dist (P.period.clock _) (P.period.clock _) = _
  rw [P.period.geodesic.1.dist_eq, Real.dist_eq,
    abs_of_neg (sub_neg.mpr (P.period.cuts.strictMono
      (show i.castSucc < i.succ from Fin.castSucc_lt_succ)))]
  ring

theorem exists_gap_annular_lift (i : Fin P.n) :
    ∃ T : OriginalPantsAnnularClockLift M (P.period.gapPiece i)
        (originalPantsHalfPlaneSeed M (P.period.gapPiece i)
          (P.period.gapSeed i).val (P.period.gapSeed i).property),
      T.lift '' T.nativeRegion = P.period.liftedGapPiece i ∧
        (T.toAnnularLine (P.leftLine i)).carrier ⊆ frontier T.nativeRegion ∧
        (T.toAnnularLine (P.rightLine i)).carrier ⊆ frontier T.nativeRegion ∧
        SimpleLineModulo (annularPairReflectionGroup T.E T.r T.x (zero_lt_one.trans T.hE) T.hr)
          (T.toAnnularLine P.line) := by
  obtain ⟨T, hT⟩ := originalPants_exists_annular_chamber_lift M (P.period.gapPiece i)
    (D.gapPiece_isHyperbolicPairOfPants P.period i) (P.period.gapSeed i).val (P.period.gapSeed i).property
  have hcomponent : connectedComponentIn (M.halfPlaneCover ⁻¹' P.period.gapPiece i)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm
        (originalPantsHalfPlaneSeed M (P.period.gapPiece i)
          (P.period.gapSeed i).val (P.period.gapSeed i).property).val) = P.period.liftedGapPiece i := by
    simpa only [originalPantsHalfPlaneSeed, Homeomorph.symm_apply_apply] using
      (P.period.liftedGapPiece_eq_component_preimage_gapPiece i).symm
  refine ⟨T, hT.trans (P.period.liftedGapPiece_eq_component_preimage_gapPiece i).symm, ?_, ?_, ?_⟩
  · apply T.toAnnularLine_frontier
    rw [hcomponent]
    exact (P.bordering_lines_frontier i).1
  · apply T.toAnnularLine_frontier
    rw [hcomponent]
    exact (P.bordering_lines_frontier i).2
  · exact T.simpleLineModulo_of_original_simple P.geodesic P.simple P.line P.line_trace

end LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriodData
