/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicLoopEssentiality
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.LocallyInjectiveIntervalLoop

/-! Two injective arcs with disjoint interiors give an embedded circle. -/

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

theorem two_arc_injOn (P Q : Path x y) (hp : Function.Injective P)
    (hq : Function.Injective Q) (hsep : ∀ t ∈ Ioo (0 : I) 1, P t ∉ range Q) :
    InjOn (P.trans Q.symm) (Ico (0 : I) 1) := by
  have hcross (s t : I) (hs : (s : ℝ) ≤ 1/2) (ht : ¬ (t : ℝ) ≤ 1/2)
      (ht' : t < 1) : P.trans Q.symm s ≠ P.trans Q.symm t := by
    rw [Path.trans_apply, dite_eq_left hs, Path.trans_apply, dite_eq_right ht]
    intro he
    rw [Path.symm_apply, Function.comp_apply] at he
    generalize hu : (⟨2 * (s : ℝ), _⟩ : I) = u at he
    generalize hv : σ (⟨2 * (t : ℝ) - 1, _⟩ : I) = v at he
    have htv : (v : ℝ) = 1 - (2 * (t : ℝ) - 1) := by subst v; rfl
    change (t : ℝ) < 1 at ht'
    have hv0 : v ≠ 0 := fun h => by rw [h] at htv; simp only [Icc.coe_zero] at htv; linarith
    have hv1 : v ≠ 1 := fun h => by rw [h] at htv; simp only [Icc.coe_one] at htv; linarith
    rcases eq_or_lt_of_le (show (0 : I) ≤ u from u.property.1) with h | h
    · exact hv0 (hq (he.symm.trans (by rw [← h, P.source, Q.source])))
    rcases eq_or_lt_of_le (show u ≤ 1 from u.property.2) with h' | h'
    · exact hv1 (hq (he.symm.trans (by rw [h', P.target, Q.target])))
    exact hsep u ⟨h, h'⟩ ⟨v, he.symm⟩
  intro s hs t ht he
  by_cases h : (s : ℝ) ≤ 1/2
  · by_cases h' : (t : ℝ) ≤ 1/2
    · rw [Path.trans_apply, dite_eq_left h, Path.trans_apply, dite_eq_left h'] at he
      have he' := congrArg Subtype.val (hp he)
      apply Subtype.ext
      dsimp at he'
      linarith
    · exact (hcross s t h h' ht.2 he).elim
  · by_cases h' : (t : ℝ) ≤ 1/2
    · exact (hcross t s h' h hs.2 he.symm).elim
    rw [Path.trans_apply, dite_eq_right h, Path.trans_apply, dite_eq_right h'] at he
    simp only [Path.symm_apply, Function.comp_apply] at he
    have he' := congrArg Subtype.val (hq he)
    apply Subtype.ext
    change 1 - (2 * (s : ℝ) - 1) = 1 - (2 * (t : ℝ) - 1) at he'
    linarith

end LowDimensionalTopology.Geometry.Surfaces
