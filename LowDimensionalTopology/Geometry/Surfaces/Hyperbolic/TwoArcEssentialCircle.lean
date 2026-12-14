/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.TwoArcLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleLiftDisplacementFiniteness

/-! The projection of a two-sided geodesic path gives a short essential simple circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {x y : X}

open LowDimensionalTopology.Geometry.Auxiliary.Topology

theorem circle_not_null_of_distinct_lift_ends {p : ℍ → X}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    [ChartedSpace ℂ X] (hp : LiZhongQC.IsUniformization Γ p)
    (c : C(Circle, X)) (F : C(I, ℍ))
    (hF : ∀ t, p (F t) = c (Circle.expLoop t)) (hne : F 0 ≠ F 1) :
    ¬ c.Nullhomotopic := by
  intro h
  obtain ⟨z, hz⟩ := circleRepresentativeLoop_null_of_null h
  obtain ⟨w, hw⟩ := hp.2.2.1 z
  have hc : LiZhongQC.Covers p 1 (constantLoop z) := by
    refine ⟨fun _ => w, continuousOn_const, ?_, by simp⟩
    intro t ht
    rw [Path.extend_apply _ ht]
    exact hw
  obtain ⟨D, _, hd⟩ :=
    LiZhongQC.s30a_fh_fwd hp Γ.one_mem hc (LiZhongQC.s30b_fh_symm hz) F hF
  exact hne (by simpa using hd.symm)

theorem exists_two_arc_essential_circle {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (P Q : Path x y) (hxy : x ≠ y) (L N : HalfPlaneLine)
    (hne : M.halfPlaneCover '' L.carrier ≠ M.halfPlaneCover '' N.carrier)
    (U V : C(I, ℍ)) (hU : ∀ t, M.halfPlaneCover (U t) = P t)
    (hV : ∀ t, M.halfPlaneCover (V t) = Q t)
    (hu : ∀ t, U t ∈ L.carrier) (hv : ∀ t, V t ∈ N.carrier)
    (hp' : Function.Injective P) (hq' : Function.Injective Q)
    (hsep : ∀ t ∈ Ioo (0 : I) 1, P t ∉ range Q) :
    ∃ (c : EssentialSimpleCircle X) (F : C(I, ℍ)), c.val = (P.trans Q.symm).toCircle ∧
      (∀ t, M.halfPlaneCover (F t) = c.val (Circle.expLoop t)) ∧
      (∀ t : I, (t : ℝ) ≤ 1/2 → F t ∈ L.carrier) ∧
      (∀ t : I, 1/2 < (t : ℝ) → M.halfPlaneCover (F t) ∈ range Q) ∧
      dist (F 0) (F 1) ≤ dist (U 0) (U 1) + dist (V 0) (V 1) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨F, hF, hL, hN, hF', hd⟩ := two_arc_lift hp P Q hxy L N hne U V hU hV hu hv
  have hc (t : I) : M.halfPlaneCover (F t) = (P.trans Q.symm).toCircle (Circle.expLoop t) := by
    rw [Circle.expLoop_apply, Path.toCircle_exp, hF]
  have hinj := path_toCircle_injective_of_injOn_Ico _ (two_arc_injOn P Q hp' hq' hsep)
  exact ⟨⟨_, hinj, circle_not_null_of_distinct_lift_ends hp _ F hc hF'⟩, F, rfl, hc, hL, hN, hd⟩

end LowDimensionalTopology.Geometry.Surfaces
