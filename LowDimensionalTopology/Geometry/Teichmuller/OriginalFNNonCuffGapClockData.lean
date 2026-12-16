/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsChordClockData

/-! Every literal gap of the original non-cuff period has actual signed
clocks, ordinary projected six feet and the same original labelled cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriodData
open Surfaces Hyperbolic LowDimensionalTopology.Geometry.Fuchsian

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {D : OriginalFNRealization M inc} {b : EssentialSimpleFreeClass X}
    (P : OriginalFNNonCuffPeriodData D b)

/-- Every gap retains its actual indexed original pants, original chamber,
all six ordinary feet and the concrete signed clock data on its two frames. -/
theorem exists_gap_chord_clock_data (i : Fin P.n) :
    ∃ (a : Fin (2 * g - 2)) (z : M.discCover ⁻¹' (D.component a).val)
      (T : OriginalPantsAnnularClockLift M (D.component a).val z)
      (_C : OriginalPantsChordClockData T (P.leftLine i) (P.rightLine i)),
      a = D.gapPantsIndex P.period i ∧ T.lift '' T.nativeRegion = P.period.liftedGapPiece i := by
  let a := D.gapPantsIndex P.period i
  let u := (P.period.gapSeed i).val
  have hu : M.halfPlaneCover u ∈ (D.component a).val := D.gapSeed_mem_indexed_pants P.period i
  have hcomp : P.period.liftedGapPiece i =
      connectedComponentIn (M.halfPlaneCover ⁻¹' (D.component a).val) u :=
    D.liftedGapPiece_eq_component_preimage_indexed_pants P.period i
  have hfront := P.bordering_lines_frontier i
  have hA : (P.leftLine i).carrier ⊆ frontier
      (connectedComponentIn (M.halfPlaneCover ⁻¹' (D.component a).val) u) := by
    rw [← hcomp]
    exact hfront.1
  have hB : (P.rightLine i).carrier ⊆ frontier
      (connectedComponentIn (M.halfPlaneCover ⁻¹' (D.component a).val) u) := by
    rw [← hcomp]
    exact hfront.2
  have hdis : Disjoint (P.leftLine i).carrier (P.rightLine i).carrier :=
    (P.period.pairwise_disjoint (Fin.castSucc_lt_succ (i := i)).ne).2.2
  have hleft : P.period.clock (P.period.cuts i.castSucc) ∈ (P.leftLine i).carrier :=
    translated_imaginaryAxisParam_range _ ▸ P.period.crossing i.castSucc
  have hright : P.period.clock (P.period.cuts i.succ) ∈ (P.rightLine i).carrier :=
    translated_imaginaryAxisParam_range _ ▸ P.period.crossing i.succ
  obtain ⟨T, C, hT⟩ := originalPants_exists_chord_clock_data M (D.component a).val
    (D.pants a).pants u hu (P.leftLine i) (P.rightLine i) P.line P.line_deck_simple
    hA hB hdis (P.period.clock (P.period.cuts i.castSucc)) (P.period.clock (P.period.cuts i.succ))
    hleft hright (P.clock_range ▸ mem_range_self _) (P.clock_range ▸ mem_range_self _)
  exact ⟨a, originalPantsHalfPlaneSeed M (D.component a).val u hu, T, C, rfl, hT.trans hcomp.symm⟩

/-- The two retained complete original ranges are literally the two supplied
normalizer clocks of that same labelled crossing gap. -/
theorem chord_clock_ranges (i : Fin P.n) {a : Fin (2 * g - 2)}
    {z : M.discCover ⁻¹' (D.component a).val}
    {T : OriginalPantsAnnularClockLift M (D.component a).val z}
    (C : OriginalPantsChordClockData T (P.leftLine i) (P.rightLine i)) :
    range C.α = range (fun r : ℝ => P.period.normalizer i.castSucc • imaginaryAxisParam r) ∧
      range C.β = range (fun r : ℝ => P.period.normalizer i.succ • imaginaryAxisParam r) := by
  exact ⟨C.α_range.trans (translated_imaginaryAxisParam_range _).symm,
    C.β_range.trans (translated_imaginaryAxisParam_range _).symm⟩

/-- Both entire projected clock ranges are exactly the prescribed original
cuffs at the left and right labels, including a self-glued repeated cuff. -/
theorem chord_clock_projected_ranges (i : Fin P.n) {a : Fin (2 * g - 2)}
    {z : M.discCover ⁻¹' (D.component a).val}
    {T : OriginalPantsAnnularClockLift M (D.component a).val z}
    (C : OriginalPantsChordClockData T (P.leftLine i) (P.rightLine i)) :
    M.halfPlaneCover '' range C.α = range (D.cuff (P.period.label i.castSucc)).curve ∧
      M.halfPlaneCover '' range C.β = range (D.cuff (P.period.label i.succ)).curve := by
  obtain ⟨hα, hβ⟩ := P.chord_clock_ranges i C
  exact ⟨(congrArg (Set.image M.halfPlaneCover) hα).trans (P.period.trace i.castSucc),
    (congrArg (Set.image M.halfPlaneCover) hβ).trans (P.period.trace i.succ)⟩

end LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriodData
