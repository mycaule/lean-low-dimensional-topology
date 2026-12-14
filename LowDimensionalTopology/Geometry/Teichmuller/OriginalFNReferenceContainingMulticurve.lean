/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceContainingGeodesic

/-! # One original FN reference containing a prescribed multicurve

Extend the given disjoint original simple geodesics to a maximal actual
family. Enumerate this family's traces, retaining each prescribed geodesic
as the literal cuff record at its own trace. The resulting complete FN
reference therefore preserves all their orientations, parameter clocks,
full periods and lengths simultaneously.

No finiteness assumption on the indexing type is necessary: the actual
maximal-family census itself supplies an embedding into `Fin (3 * g - 3)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- Assemble one complete reference from an actual pants cut, choosing all
prescribed cuff records themselves rather than other parametrizations of
their traces. The labels of the prescribed records are injective. -/
theorem original_fn_reference_containing_multicurve_of_pants
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L)
    (hpants : ∀ P ∈ geodesicComplementComponents L,
      IsHyperbolicPairOfPants M P)
    {ι : Type*} (q : ι → OriginalClosedGeodesic M)
    (hsimple : ∀ i,
      Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdistinct : Function.Injective (fun i => range (q i).curve))
    (hqL : ∀ i, range (q i).curve ∈ L) :
    ∃ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M inc)
      (label : ι ↪ Fin (3 * g - 3)), ∀ i, D.cuff (label i) = q i := by
  classical
  obtain ⟨hfin, hcfin, hcard, hccard⟩ :=
    original_closed_geodesicCut_cardinalities_of_pants R hg hgenus hL hpants
  let : Fintype L := hfin.fintype
  let : Fintype {P : Set X // P ∈ geodesicComplementComponents L} := hcfin.fintype
  let E : Fin (3 * g - 3) ≃ L := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard)).symm
  let Ecomp : Fin (2 * g - 2) ≃
      {P : Set X // P ∈ geodesicComplementComponents L} :=
    (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hccard)).symm
  have hex (C : L) := hL.1 C.val C.property
  let pick (C : L) : OriginalClosedGeodesic M :=
    if h : ∃ i, range (q i).curve = C.val then q h.choose else (hex C).choose
  have hpick_simple (C : L) :
      Function.Injective ((pick C).periodic.lift : AddCircle (1 : ℝ) → X) := by
    by_cases h : ∃ i, range (q i).curve = C.val
    · have he : pick C = q h.choose := dite_eq_left h
      rw [he]
      exact hsimple h.choose
    · have he : pick C = (hex C).choose := dite_eq_right h
      rw [he]
      exact (hex C).choose_spec.1
  have hpick_trace (C : L) : range (pick C).curve = C.val := by
    dsimp only [pick]
    split_ifs with h
    · exact h.choose_spec
    · exact (hex C).choose_spec.2
  have hpick_given (i : ι) : pick ⟨range (q i).curve, hqL i⟩ = q i := by
    dsimp only [pick]
    split_ifs with h
    · exact congrArg q (hdistinct h.choose_spec)
    · exact (h ⟨i, rfl⟩).elim
  let global := fun j => pick (E j)
  have hglobal : range (fun j => range (global j).curve) = L := by
    ext C
    constructor
    · rintro ⟨j, rfl⟩
      change range (pick (E j)).curve ∈ L
      rw [hpick_trace]
      exact (E j).property
    · intro hC
      refine ⟨E.symm ⟨C, hC⟩, ?_⟩
      change range (pick (E (E.symm ⟨C, hC⟩))).curve = C
      rw [hpick_trace, Equiv.apply_symm_apply]
  have hglobal_distinct : Function.Injective (fun j => range (global j).curve) := by
    intro i j h
    apply E.injective
    exact Subtype.ext ((hpick_trace (E i)).symm.trans (h.trans (hpick_trace (E j))))
  let component : Fin (2 * g - 2) ≃
      {P : Set X // P ∈ geodesicComplementComponents
        (range (fun j => range (global j).curve))} :=
    Ecomp.trans (Set.equivOfEq (congrArg geodesicComplementComponents hglobal.symm))
  obtain ⟨inc, D, hD, _⟩ := exists_original_fn_realization_of_pants M global
    (fun j => hpick_simple (E j)) hglobal_distinct (hglobal.symm ▸ hL) component
    (by simpa only [hglobal] using hpants)
  let label : ι ↪ Fin (3 * g - 3) :=
    { toFun := fun i => E.symm ⟨range (q i).curve, hqL i⟩
      inj' := by
        intro i j h
        apply hdistinct
        have he := congrArg (fun k => (E k).val) h
        simpa only [Equiv.apply_symm_apply] using he }
  refine ⟨inc, D, label, ?_⟩
  intro i
  rw [hD]
  change pick (E (E.symm ⟨range (q i).curve, hqL i⟩)) = q i
  rw [Equiv.apply_symm_apply]
  exact hpick_given i

/-- Any prescribed disjoint, trace-distinct family of original simple
closed geodesics lies in one complete original FN reference, with each
given oriented and parametrized geodesic retained as an equal cuff record.
The actual construction also proves that its indexing type is finite. -/
theorem originalFNReferenceContainingMulticurve_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {ι : Type*} (q : ι → OriginalClosedGeodesic M)
    (hsimple : ∀ i,
      Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdistinct : Function.Injective (fun i => range (q i).curve))
    (hdisjoint : Pairwise (fun i j => Disjoint (range (q i).curve) (range (q j).curve))) :
    ∃ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M inc)
      (label : ι ↪ Fin (3 * g - 3)), ∀ i, D.cuff (label i) = q i := by
  have hfamily : IsSimpleGeodesicFamily M (range (fun i => range (q i).curve)) := by
    refine ⟨?_, ?_⟩
    · rintro C ⟨i, rfl⟩
      exact ⟨q i, hsimple i, rfl⟩
    · rintro C ⟨i, rfl⟩ D ⟨j, rfl⟩ hne
      exact hdisjoint (fun hij => hne (congrArg (fun k => range (q k).curve) hij))
  obtain ⟨L, hsub, hL⟩ := hfamily.exists_decomposingSystem_superset
  exact original_fn_reference_containing_multicurve_of_pants R hg hgenus hL.1
    (fun P hP => hL.isHyperbolicPairOfPants_of_mem R hg hgenus P hP)
    q hsimple hdistinct (fun i => hsub ⟨i, rfl⟩)

end LowDimensionalTopology.Geometry.Teichmuller
