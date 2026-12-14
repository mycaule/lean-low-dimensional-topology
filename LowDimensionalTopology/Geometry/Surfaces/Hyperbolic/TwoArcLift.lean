/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleTwoArcLoop
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicFiniteIntersection

/-! Align lifts of the two arcs at their common end and control the resulting displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {x y : X}

variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem two_arc_lift (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (P Q : Path x y) (hxy : x ≠ y) (L N : HalfPlaneLine)
    (hne : M.halfPlaneCover '' L.carrier ≠ M.halfPlaneCover '' N.carrier)
    (U V : C(I, ℍ)) (hU : ∀ t, M.halfPlaneCover (U t) = P t)
    (hV : ∀ t, M.halfPlaneCover (V t) = Q t)
    (hu : ∀ t, U t ∈ L.carrier) (hv : ∀ t, V t ∈ N.carrier) :
    ∃ F : C(I, ℍ), (∀ t, M.halfPlaneCover (F t) = (P.trans Q.symm) t) ∧
      (∀ t : I, (t : ℝ) ≤ 1/2 → F t ∈ L.carrier) ∧
      (∀ t : I, 1/2 < (t : ℝ) → M.halfPlaneCover (F t) ∈ range Q) ∧
      F 0 ≠ F 1 ∧ dist (F 0) (F 1) ≤ dist (U 0) (U 1) + dist (V 0) (V 1) := by
  let := R.toRiemannAtlas.toChartedSpace
  have hclose : M.halfPlaneCover (V 1) = M.halfPlaneCover (U 1) := by
    rw [hU, hV, P.target, Q.target]
  obtain ⟨D, hD, hd⟩ := (hp.2.2.2 (V 1) (U 1)).mp hclose
  let N' := N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ D)
  have hN : N'.carrier = (D • · : ℍ → ℍ) '' N.carrier := N.realGLMap_carrier _
  have hNL : L ≠ N' := by
    intro he
    apply hne
    rw [he, hN, ← image_comp]
    exact congrArg (fun f : ℍ → X => f '' N.carrier)
      (funext (LiZhongQC.s30a_p_smul hp hD))
  have hne' : U 0 ≠ D • V 0 := by
    intro h
    have h₀ : U 0 ∈ L.carrier ∩ N'.carrier := ⟨hu _, hN ▸ ⟨V 0, hv _, h.symm⟩⟩
    have h₁ : U 1 ∈ L.carrier ∩ N'.carrier := ⟨hu _, hN ▸ ⟨V 1, hv _, hd⟩⟩
    have he := congrArg M.halfPlaneCover (HalfPlaneLine.inter_subsingleton hNL h₀ h₁)
    rw [hU, hU, P.source, P.target] at he
    exact hxy he
  let A : Path (U 0) (U 1) := ⟨U, rfl, rfl⟩
  let B : Path (D • V 0) (U 1) :=
    ⟨⟨fun t => D • V t, (continuous_const_smul D).comp V.continuous⟩, rfl, hd⟩
  let F := A.trans B.symm
  have hF (t : I) : M.halfPlaneCover (F t) = (P.trans Q.symm) t := by
    simp only [F, Path.trans_apply]
    split
    · exact hU _
    · exact (LiZhongQC.s30a_p_smul hp hD _).trans (hV _)
  refine ⟨F.toContinuousMap, hF, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change A.trans B.symm t ∈ _
    rw [Path.trans_apply, dite_eq_left ht]
    exact hu _
  · intro t ht
    change M.halfPlaneCover (F t) ∈ _
    rw [hF, Path.trans_apply, dite_eq_right (not_le.mpr ht)]
    exact mem_range_self _
  · change F 0 ≠ F 1
    rwa [F.source, F.target]
  · change dist (F 0) (F 1) ≤ _
    rw [F.source, F.target]
    apply (dist_triangle _ (U 1) _).trans
    apply add_le_add le_rfl
    rw [← hd, dist_comm (D • V 1)]
    exact (hSLIsometry D).dist_eq _ _ |>.le

end LowDimensionalTopology.Geometry.Surfaces
