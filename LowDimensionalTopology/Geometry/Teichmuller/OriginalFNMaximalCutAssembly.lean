/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNInitialIncidence

/-! Maximality and the actual FN realization follow from the absence
of simple original closed geodesics in the actual complementary pieces.
The connected trace of any proposed new cuff lies in one of those pieces.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A simple original geodesic family is maximal when none of its actual
complementary components contains an entire simple original geodesic. -/
theorem IsSimpleGeodesicFamily.isGeodesicDecomposingSystem_of_no_simple_interior
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L)
    (hno : ∀ P ∈ geodesicComplementComponents L, ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) → ¬ range q.curve ⊆ P) :
    IsGeodesicDecomposingSystem M L := by
  refine ⟨hL, ?_⟩
  intro N hN hLN T hTN
  by_contra hTL
  obtain ⟨q, hq, rfl⟩ := hN.1 T hTN
  have htrace : range q.curve ⊆ (⋃₀ L)ᶜ := by
    intro x hx hxL
    obtain ⟨S, hSL, hxS⟩ := hxL
    have hne : range q.curve ≠ S := by
      intro h
      apply hTL
      rw [h]
      exact hSL
    exact disjoint_left.mp (hN.2 hTN (hLN hSL) hne) hx hxS
  have hqP : range q.curve ⊆ connectedComponentIn (⋃₀ L)ᶜ (q.curve 0) :=
    (isPreconnected_range q.continuous).subset_connectedComponentIn ⟨0, rfl⟩ htrace
  exact hno _ ⟨q.curve 0, htrace ⟨0, rfl⟩, rfl⟩ q hq hqP

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- The actual pants and the genuine obstruction to new simple cuffs
produce the entire original FN realization, including maximality, both
intrinsic copies of every cuff, and all shortest orthogonal seams. -/
theorem exists_original_fn_realization_of_pants_and_no_simple_interior
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {g : ℕ}
    (global : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (hsimple : ∀ j, Function.Injective ((global j).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdistinct : Function.Injective (fun j => range (global j).curve))
    (hfamily : IsSimpleGeodesicFamily M (range (fun j => range (global j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (global j).curve))})
    (hpants : ∀ C ∈ geodesicComplementComponents (range (fun j => range (global j).curve)),
      IsHyperbolicPairOfPants M C)
    (hno : ∀ C ∈ geodesicComplementComponents (range (fun j => range (global j).curve)),
      ∀ q : OriginalClosedGeodesic M,
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) → ¬ range q.curve ⊆ C) :
    ∃ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M inc),
      D.cuff = global ∧ ∀ a, (D.component a).val = (component a).val := by
  exact exists_original_fn_realization_of_actual_pants M global hsimple hdistinct
    (hfamily.isGeodesicDecomposingSystem_of_no_simple_interior hno) component hpants

end LowDimensionalTopology.Geometry.Teichmuller
