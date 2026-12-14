/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNoncompactUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicLoopEssentiality

/-! Actual closed geodesics and their essential full-period circle maps
on arbitrary original complete hyperbolic quotients. Hyperbolicity comes
from the given original local geodesic itself, without compactness of the
whole quotient surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller

/-- A genuine original closed geodesic is not nullhomotopic, including
when its complete original quotient has funnels or infinite area. -/
theorem OriginalClosedGeodesic.not_isNullHomotopicLoop_general
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) :
    ¬ IsNullHomotopicLoop q.toLoop :=
  q.not_nullHomotopic_of_actual_cover

/-- Single traversal produces an actual essential embedded circle with
the same full original trace and oriented free homotopy class, without a
compactness assumption on the ambient original quotient. -/
theorem OriginalClosedGeodesic.exists_essentialSimpleCircle_general
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ c : EssentialSimpleCircle X,
      range c.val = range q.curve ∧
        LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  let c : C(Circle, X) :=
    ⟨fun z => q.periodic.lift (e.symm z), hcont.comp e.symm.continuous⟩
  have hexp (t : unitInterval) : e ((t : ℝ) : AddCircle (1 : ℝ)) = Circle.expLoop t := by
    dsimp only [e]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.expLoop_apply]
    simp only [div_one]
  have hfree : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c) q.toLoop := by
    apply LiZhongQC.s30b_fh_of_eq
    intro t
    change q.periodic.lift (e.symm (Circle.expLoop t)) = q.curve (t : ℝ)
    simpa only [← hexp t, e.symm_apply_apply] using q.periodic.lift_coe (t : ℝ)
  have hrange : range c = range q.curve := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hmem (w : AddCircle (1 : ℝ)) : q.periodic.lift w ∈ range q.curve := by
        induction w using QuotientAddGroup.induction_on with
        | H t => exact ⟨t, rfl⟩
      exact hmem (e.symm z)
    · rintro ⟨t, rfl⟩
      refine ⟨e (t : AddCircle (1 : ℝ)), ?_⟩
      change q.periodic.lift (e.symm (e (t : AddCircle (1 : ℝ)))) = q.curve t
      simpa only [e.symm_apply_apply] using q.periodic.lift_coe t
  have hnon : ¬ c.Nullhomotopic := by
    intro hc
    obtain ⟨x, hx⟩ := circleRepresentativeLoop_null_of_null hc
    exact q.not_isNullHomotopicLoop_general
      ⟨x, LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hfree) hx⟩
  exact ⟨⟨c, hq.comp e.symm.injective, hnon⟩, hrange, hfree⟩

end LowDimensionalTopology.Geometry.Surfaces
