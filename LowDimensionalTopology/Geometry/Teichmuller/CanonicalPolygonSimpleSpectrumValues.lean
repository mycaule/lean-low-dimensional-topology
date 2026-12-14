/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalPolygonWordCovers
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeGeodesicLengthWordCovers
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrum
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassHomeomorph
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.CoveredLoops

/-! A polygon simple circle is pulled back through the prescribed
original marking. Its full once-around marked spectrum value is the full
translation length of its actual canonical endpoint matrix, retaining the
entire covering path rather than only its projected trace.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The actual polygon loop class gives the full original marked spectrum
coordinate on the same target and the same normalized canonical model. -/
theorem markedSpectrum_polygonCircle_eq_native_translation
    (P : NormalizedCanonicalFuchsianModel hg e m)
    (c : EssentialSimpleCircle (PolygonQuotient g))
    (β : Path (boundaryBase g).val (boundaryBase g).val)
    (hβ : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) ⟨_, β⟩)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : P.BasedLoopMatrixAction
      (β.map (e.symm.trans m.marking.toHomeomorph).continuous) A)
    (ht : 4 < (Matrix.trace A.val) ^ 2) :
    (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus (TeichmullerSpace.mk m)
      (c.mapHomeomorph e.symm).freeClass : ℝ) = hTranslationLength (hSLIsometry A) := by
  let H := e.symm.trans m.marking.toHomeomorph
  have hmap : LiZhongQC.FreelyHomotopic
      ⟨m.markingMap (circleRepresentativeLoop (c.mapHomeomorph e.symm).val).1,
        (circleRepresentativeLoop (c.mapHomeomorph e.symm).val).2.map m.markingMap.continuous⟩
      ⟨H (boundaryBase g).val, β.map H.continuous⟩ :=
    LiZhongQC.s30b_fh_map H.continuous hβ
  have hdeck := P.preserves_cover_of_basedLoopMatrixAction hA
  have hcov := P.covers_of_basedLoopMatrixAction hA
  rw [markedLengthSpectrum_apply,
    markedGeodesicLength_mk_eq_freeLength_of_freelyHomotopic R hg hgenus
      (circleRepresentativeLoop (c.mapHomeomorph e.symm).val) m P.model _ hmap]
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hh : LiZhongQC.IsHyperbolic A := by
    change 2 < |LiZhongQC.slTrace A|
    have htr : LiZhongQC.slTrace A = Matrix.trace A.val := by
      simp only [LiZhongQC.slTrace, Matrix.trace_fin_two]
    rw [htr]
    nlinarith [sq_abs (Matrix.trace A.val), abs_nonneg (Matrix.trace A.val)]
  change (LiZhongQC.freeHomotopyLength P.model.halfPlaneCover
    ⟨(m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val, β.map H.continuous⟩).toReal = _
  rw [LiZhongQC.s30a_len_hyp hp ((hΓ A).2 hdeck) hh hcov,
    ENNReal.toReal_ofReal (LiZhongQC.s30a_tl_pos hh).le, liZhong_translationLength_eq_native A hh]

/-- The same original circle coordinate retains that exact full length
on the literal native Fricke coordinate vector of this marked target. -/
theorem frickeSpectrum_polygonCircle_eq_native_translation
    (hModels : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ n : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hModels n))
    (P : NormalizedCanonicalFuchsianModel hg e m)
    (c : EssentialSimpleCircle (PolygonQuotient g))
    (β : Path (boundaryBase g).val (boundaryBase g).val)
    (hβ : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) ⟨_, β⟩)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : P.BasedLoopMatrixAction
      (β.map (e.symm.trans m.marking.toHomeomorph).continuous) A)
    (ht : 4 < (Matrix.trace A.val) ^ 2) :
    (frickeMarkedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus hModels hAlt
      ⟨finiteFrickeCoordinates hModels (TeichmullerSpace.mk m), ⟨TeichmullerSpace.mk m, rfl⟩⟩
      (c.mapHomeomorph e.symm).freeClass : ℝ) = hTranslationLength (hSLIsometry A) := by
  change frickeGeodesicLength R hg hgenus hModels hAlt
    (circleRepresentativeLoop (c.mapHomeomorph e.symm).val) _ = _
  rw [frickeGeodesicLength_coordinates]
  exact markedSpectrum_polygonCircle_eq_native_translation R hg hgenus P c β hβ A hA ht

end LowDimensionalTopology.Geometry.Teichmuller
