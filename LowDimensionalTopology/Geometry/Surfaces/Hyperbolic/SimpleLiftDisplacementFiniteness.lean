/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleGeodesicClassLengthFiniteness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircleParameter
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent

/-! A short lifted traversal determines one of finitely many simple free classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)

theorem OriginalClosedGeodesic.length_le_lift_distance
    {Y : Type} [TopologicalSpace Y] {S : RiemannSurface Y} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic N) (α : LiZhongQC.Loop Y)
    (hf : LiZhongQC.FreelyHomotopic q.toLoop α) (F : C(I, ℍ))
    (hF : ∀ t, N.halfPlaneCover (F t) = α.2 t) :
    q.length.toReal ≤ dist (F 0) (F 1) := by
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _, hp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, hc, hA', ht⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨D, _, hD⟩ := LiZhongQC.s30a_fh_fwd hp hA hc hf F hF
  rw [q.length_eq_translationLength_of_covers hp A hA ht hc,
    ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos A hA' ht).le, hD]
  have hb : BddBelow (range (hDisplacement (hSLIsometry A))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact dist_nonneg
  have h := csInf_le hb (mem_range_self (D⁻¹ • F 0))
  have he := (hSLIsometry D).dist_eq (D⁻¹ • F 0) (A • D⁻¹ • F 0)
  simp only [hSLIsometry_apply, smul_inv_smul] at he
  rw [mul_smul, mul_smul, he]
  exact h

/-- The length bound is tested on a single lift. No smoothness assumptions
are imposed on the simple circle itself. -/
def shortSimpleClasses (T : ℝ) : Set (EssentialSimpleFreeClass X) :=
  {a | ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
    q.length.toReal ≤ T ∧ ∃ c : EssentialSimpleCircle X, range c.val = range q.curve ∧ c.freeClass = a}

theorem shortSimpleClasses_finite (T : ℝ) : (shortSimpleClasses R M T).Finite :=
  R.bounded_simpleGeodesicFreeClasses_finite M T

include hg hR in
theorem mem_shortSimpleClasses_of_lift (c : EssentialSimpleCircle X) (F : C(I, ℍ))
    (hF : ∀ t, M.halfPlaneCover (F t) = c.val (Circle.expLoop t))
    {T : ℝ} (ht : dist (F 0) (F 1) ≤ T) : c.freeClass ∈ shortSimpleClasses R M T := by
  let := R.compactSpace
  obtain ⟨q, hf, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hR c
  obtain ⟨c', _, he, hf'⟩ := q.exists_essentialSimpleCircle_parameter hq
  have hcl : c'.freeClass = c.freeClass := by
    apply (c'.freeClass_eq_iff c).mpr
    exact Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
      (LiZhongQC.s30b_fh_trans hf' (LiZhongQC.s30b_fh_symm hf)))
  exact ⟨q, hq, (q.length_le_lift_distance _ (LiZhongQC.s30b_fh_symm hf) F hF).trans ht,
    c', he, hcl⟩

end LowDimensionalTopology.Geometry.Surfaces
