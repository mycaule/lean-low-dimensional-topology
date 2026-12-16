/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffGapClockData

/-! The full actual six-foot signed clock output for every literal original
FN gap, including both complete original cuff traces and ordinary foot zeros. -/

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

/-- Every gap has actual complete clocks on the very same given two frame
axes, based at actual projected ordinary seam feet. The exact two-cuff or
returning formula uses the same actual annular half cuff periods. -/
theorem exists_gap_chord_clocks (gap : Fin P.n) :
    ∃ (a : Fin (2 * g - 2)) (z : M.discCover ⁻¹' (D.component a).val)
      (T : OriginalPantsAnnularClockLift M (D.component a).val z)
      (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ),
      let S := annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr
      let H := annularHalfCuffLength T.E T.r T.x T.hE T.hr
      a = D.gapPantsIndex P.period gap ∧
      T.lift '' T.nativeRegion = P.period.liftedGapPiece gap ∧
      (S 0).OrthogonalAt K12 p12 ∧ (S 1).OrthogonalAt K12 p21 ∧
      (S 1).OrthogonalAt K23 p23 ∧ (S 2).OrthogonalAt K23 p32 ∧
      (S 2).OrthogonalAt K31 p31 ∧ (S 0).OrthogonalAt K31 p13 ∧
      ∃ (i j k : Fin 3) (α β : ℝ → ℍ), IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = range (fun r : ℝ => P.period.normalizer gap.castSucc • imaginaryAxisParam r) ∧
      range β = range (fun r : ℝ => P.period.normalizer gap.succ • imaginaryAxisParam r) ∧
      M.halfPlaneCover '' range α = range (D.cuff (P.period.label gap.castSucc)).curve ∧
      M.halfPlaneCover '' range β = range (D.cuff (P.period.label gap.succ)).curve ∧
      (∃ l : Fin 6, M.halfPlaneCover (α 0) =
        T.project (T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l))) ∧
      (∃ l : Fin 6, M.halfPlaneCover (β 0) =
        T.project (T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l))) ∧
      ((∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        pantsSeamCoefficient (H i) (H j) (H k) * Real.cosh u * Real.cosh v) ∨
       (∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        2 * pantsReturnProfile (H i) (H j) (H k) u * pantsReturnProfile (H i) (H j) (H k) v)) := by
  obtain ⟨a, z, T, C, ha, hT⟩ := P.exists_gap_chord_clock_data gap
  obtain ⟨hα, hβ⟩ := P.chord_clock_ranges gap C
  obtain ⟨hαp, hβp⟩ := P.chord_clock_projected_ranges gap C
  exact ⟨a, z, T, C.K12, C.K23, C.K31, C.p12, C.p21, C.p23, C.p32, C.p31, C.p13,
    ha, hT, C.h12, C.h21, C.h23, C.h32, C.h31, C.h13,
    C.i, C.j, C.k, C.α, C.β, C.α_geodesic, C.β_geodesic,
    hα, hβ, hαp, hβp, C.α_foot, C.β_foot, C.formula⟩

end LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriodData
