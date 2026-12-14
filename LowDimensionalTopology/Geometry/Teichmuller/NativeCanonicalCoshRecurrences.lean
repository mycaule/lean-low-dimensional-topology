/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalPolygonSimpleSpectrumValues
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalBetaExpansion
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.DiagonalCrossingLengthRecurrence
public import LowDimensionalTopology.Geometry.Surfaces.PositiveSpectrumCoshRecurrences

/-! Four actual simple representatives of the specified final polygon
words give a nondegenerate trace recurrence on the whole original native
Fricke image. Every value is identified through its full original marked
covering path; no unmarked spectrum or replacement class is introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic

/-- The final canonical crossing pair supplies the same actual
nondegenerate four-class recurrence at every original marked point. -/
theorem frickeMarkedLengthSpectrum_coshRecurrences_of_polygon_circles
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 1 < g) (hgenus : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hModels : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hModels m))
    (cA cB cAB cABinv : EssentialSimpleCircle (PolygonQuotient g))
    (hA : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cA.val)
      ⟨(boundaryBase g).val, positivePolygonLoop (finalHandle hg, 0)⟩)
    (hB : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cB.val)
      ⟨(boundaryBase g).val, positivePolygonLoop (finalHandle hg, 1)⟩)
    (hAB : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cAB.val)
      ⟨(boundaryBase g).val, (positivePolygonLoop (finalHandle hg, 0)).trans
        (positivePolygonLoop (finalHandle hg, 1))⟩)
    (hABinv : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cABinv.val)
      ⟨(boundaryBase g).val, (positivePolygonLoop (finalHandle hg, 0)).trans
        (positivePolygonLoop (finalHandle hg, 1)).symm⟩) :
    PositiveSpectrumCoshRecurrences
      (frickeMarkedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus hModels hAlt) := by
  let a := (cA.mapHomeomorph e.symm).freeClass
  let b := (cB.mapHomeomorph e.symm).freeClass
  let p := (cAB.mapHomeomorph e.symm).freeClass
  let q := (cABinv.mapHomeomorph e.symm).freeClass
  let L := frickeMarkedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus hModels hAlt
  have hat (m : MarkedRiemannSurface.{0, 0} R) :
      let v : nativeFrickeImage hModels :=
        ⟨finiteFrickeCoordinates hModels (TeichmullerSpace.mk m), ⟨TeichmullerSpace.mk m, rfl⟩⟩
      Real.cosh ((L v p : ℝ) / 2) + Real.cosh ((L v q : ℝ) / 2) =
        2 * Real.cosh ((L v a : ℝ) / 2) * Real.cosh ((L v b : ℝ) / 2) ∧
        max (L v p : ℝ) (L v q : ℝ) < (L v a : ℝ) + (L v b : ℝ) := by
    let P := chosenCanonicalModel hModels m
    let A := P.matrices (finalHandle hg, 0)
    let B := P.matrices (finalHandle hg, 1)
    let H := e.symm.trans m.marking.toHomeomorph
    let α := positivePolygonLoop (finalHandle hg, 0)
    let β := positivePolygonLoop (finalHandle hg, 1)
    have hActA : P.BasedLoopMatrixAction (α.map H.continuous) A :=
      P.basedLoopMatrixAction_polygon (finalHandle hg, 0)
    have hActB : P.BasedLoopMatrixAction (β.map H.continuous) B :=
      P.basedLoopMatrixAction_polygon (finalHandle hg, 1)
    have hActP : P.BasedLoopMatrixAction ((α.trans β).map H.continuous) (A * B) := by
      exact P.basedLoopMatrixAction_map_trans α β hActA hActB
    have hActQ : P.BasedLoopMatrixAction ((α.trans β.symm).map H.continuous) (A * B⁻¹) := by
      exact P.basedLoopMatrixAction_map_trans α β.symm hActA
        (P.basedLoopMatrixAction_map_symm β hActB)
    obtain ⟨hB01, hB10, hBexp⟩ := P.final_beta_diagonal_expanding
    have hAcross : 0 < A 0 1 * A 1 0 := hAlt m
    obtain ⟨htA, htB, htP, htQ, _⟩ :=
      diagonal_crossing_absolute_trace_recurrence A B hAcross hB01 hB10 hBexp
    have ha := frickeSpectrum_polygonCircle_eq_native_translation R hg hgenus hModels hAlt
      P cA α hA A hActA htA
    have hb := frickeSpectrum_polygonCircle_eq_native_translation R hg hgenus hModels hAlt
      P cB β hB B hActB htB
    have hp := frickeSpectrum_polygonCircle_eq_native_translation R hg hgenus hModels hAlt
      P cAB (α.trans β) hAB (A * B) hActP htP
    have hq := frickeSpectrum_polygonCircle_eq_native_translation R hg hgenus hModels hAlt
      P cABinv (α.trans β.symm) hABinv (A * B⁻¹) hActQ htQ
    dsimp [L, a, b, p, q]
    rw [ha, hb, hp, hq]
    exact diagonal_crossing_length_recurrence A B hAcross hB01 hB10 hBexp
  have hall (v : nativeFrickeImage hModels) :
      Real.cosh ((L v p : ℝ) / 2) + Real.cosh ((L v q : ℝ) / 2) =
        2 * Real.cosh ((L v a : ℝ) / 2) * Real.cosh ((L v b : ℝ) / 2) ∧
        max (L v p : ℝ) (L v q : ℝ) < (L v a : ℝ) + (L v b : ℝ) := by
    obtain ⟨z, hz⟩ := (mem_nativeFrickeImage_iff hModels v.val).mp v.property
    obtain ⟨m, rfl⟩ := Quotient.exists_rep z
    have heq : v = ⟨finiteFrickeCoordinates hModels (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ := Subtype.ext hz.symm
    rw [heq]
    exact hat m
  intro v
  exact ⟨p, q, a, b, fun w => (hall w).1, (hall v).2.ne⟩

end LowDimensionalTopology.Geometry.Teichmuller
