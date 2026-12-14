/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ClosedPantsCardinalitiesOfPants
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecomposingSystemExistence
public import LowDimensionalTopology.Unproved.Teichmuller.OriginalFNReferenceContainingGeodesic

/-! # A complete original FN reference retaining a prescribed literal cuff

Enumerate the actual finite family and its entire complement, choosing the
prescribed original geodesic itself at its trace. The original orientation,
clock, full period and length are therefore retained by equality of records.
Actual pants recognition remains an explicit hypothesis in this assembly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- Any genuine original pants cut containing the prescribed simple cuff
produces complete FN data with a labelled cuff exactly equal to that cuff. -/
theorem original_fn_reference_containing_geodesic_of_pants
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L)
    (hpants : ∀ P ∈ geodesicComplementComponents L, IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hqL : range q.curve ∈ L) :
    Unproved.Teichmuller.OriginalFNReferenceContainingGeodesic R g M q := by
  classical
  obtain ⟨hfin, hcfin, hcard, hccard⟩ :=
    original_closed_geodesicCut_cardinalities_of_pants R hg hgenus hL hpants
  let : Fintype L := hfin.fintype
  let : Fintype {P : Set X // P ∈ geodesicComplementComponents L} := hcfin.fintype
  let E : Fin (3 * g - 3) ≃ L := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard)).symm
  let Ecomp : Fin (2 * g - 2) ≃
      {P : Set X // P ∈ geodesicComplementComponents L} := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hccard)).symm
  have hex (C : L) := hL.1 C.val C.property
  let pick (C : L) : OriginalClosedGeodesic M :=
    if C.val = range q.curve then q else (hex C).choose
  have hsimple (C : L) :
      Function.Injective ((pick C).periodic.lift : AddCircle (1 : ℝ) → X) := by
    by_cases h : C.val = range q.curve
    · have he : pick C = q := ite_eq_left h
      rw [he]
      exact hq
    · have he : pick C = (hex C).choose := ite_eq_right h
      rw [he]
      exact (hex C).choose_spec.1
  have htrace (C : L) : range (pick C).curve = C.val := by
    dsimp only [pick]
    split_ifs with h
    · exact h.symm
    · exact (hex C).choose_spec.2
  let global := fun j => pick (E j)
  have hglobal : range (fun j => range (global j).curve) = L := by
    ext C
    constructor
    · rintro ⟨j, rfl⟩
      change range (pick (E j)).curve ∈ L
      rw [htrace]
      exact (E j).property
    · intro hC
      refine ⟨E.symm ⟨C, hC⟩, ?_⟩
      change range (pick (E (E.symm ⟨C, hC⟩))).curve = C
      rw [htrace, Equiv.apply_symm_apply]
  have hdistinct : Function.Injective (fun j => range (global j).curve) := by
    intro i j h
    apply E.injective
    exact Subtype.ext ((htrace (E i)).symm.trans (h.trans (htrace (E j))))
  let component : Fin (2 * g - 2) ≃
      {P : Set X // P ∈ geodesicComplementComponents (range (fun j => range (global j).curve))} :=
    Ecomp.trans (Set.equivOfEq (congrArg geodesicComplementComponents hglobal.symm))
  obtain ⟨inc, D, hD, _⟩ := exists_original_fn_realization_of_pants M global
    (fun j => hsimple (E j)) hdistinct (hglobal.symm ▸ hL) component
    (by simpa only [hglobal] using hpants)
  refine ⟨inc, D, E.symm ⟨range q.curve, hqL⟩, ?_⟩
  rw [hD]
  simp [global, pick]

/-- Extend the singleton of the prescribed simple geodesic by the existing
maximal-family theorem. Once the actual components of maximal systems are
recognized as pants, the complete reference retains the same literal cuff. -/
theorem original_fn_reference_containing_geodesic_of_maximal_pants
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (hrecognize : ∀ L : Set (Set X), IsGeodesicDecomposingSystem M L →
      ∀ P ∈ geodesicComplementComponents L, IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    Unproved.Teichmuller.OriginalFNReferenceContainingGeodesic R g M q := by
  have hsingle : IsSimpleGeodesicFamily M {range q.curve} := by
    refine ⟨?_, Set.pairwise_singleton _ _⟩
    intro C hC
    rcases Set.mem_singleton_iff.mp hC with rfl
    exact ⟨q, hq, rfl⟩
  obtain ⟨L, hsub, hL⟩ := hsingle.exists_decomposingSystem_superset
  exact original_fn_reference_containing_geodesic_of_pants R hg hgenus hL.1
    (hrecognize L hL) q hq (hsub (mem_singleton _))

end LowDimensionalTopology.Geometry.Teichmuller
