/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFinitePantsHomeomorph
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNQuotientCuffImages

/-! Genuine closed-piece comparisons descend from the reconstructed
original reference to the SAME literal finite target quotient. Every
original cuff is sent to its specified whole target cuff, pointwise
through an actual trace homeomorphism. No global marking is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R₀ : ClosedRiemannSurface X}
    {M₀ : HyperbolicSurfaceModel R₀.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M₀ inc)

/-- The actual closed-core boundary and its original global cuff are
homeomorphic by the SAME original intrinsic projection. -/
def OriginalFNRealization.referenceCoreCuffGlobalHomeomorph
    (s : Fin (3 * g - 3) × Fin 2) :
    range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2) ≃ₜ
      range (D.cuff s.1).curve :=
  (originalPantsCuffTraceHomeomorph (D.pants (inc.copy s).1).kernel
    ((D.pants (inc.copy s).1).cuff (inc.copy s).2) (D.reference_cuff_trace _ _)).trans
      (D.copyCuffProjectionHomeomorph s)

theorem OriginalFNRealization.referenceCoreCuffGlobalHomeomorph_val
    (s : Fin (3 * g - 3) × Fin 2)
    (z : range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2)) :
    (D.referenceCoreCuffGlobalHomeomorph s z).val =
      (D.pants (inc.copy s).1).projection z.val.val :=
  D.copyCuffProjectionHomeomorph_val s _

section Target
variable {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hd : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
    (E : ∀ a, closure (D.pants a).kernel ≃ₜ closure (U a))
    (b : ∀ s : Fin (3 * g - 3) × Fin 2,
      range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2) ≃ₜ
        range (originalPantsCuffParameter (U (inc.copy s).1)
          (q (inc.copy s).1 (inc.copy s).2) (ht _ _)))
    (hEb : ∀ s z, E (inc.copy s).1 z.val = (b s z).val)
    (hpair : ∀ j z, b (j, 1) (D.referenceCoreBoundaryMap j z) =
      originalPantsCoreBoundaryMap inc R M U q ht H j (b (j, 0) z))

/-- Actual component maps descend to the SAME literal target quotient. -/
def OriginalFNRealization.closedPantsQuotientHomeomorph :
    Quotient D.referenceFinitePantsSetoid ≃ₜ
      Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H) := by
  let (a : Fin (2 * g - 2)) : T2Space (D.pants a).Extension := (D.pants a).riemannSurface.t2Space
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  exact finitePantsGluing_componentHomeomorph inc
    (fun a => closure (D.pants a).kernel) (fun a => closure (U a))
    D.referenceCuffParameter (fun a i => originalPantsCuffParameter (U a) (q a i) (ht a i))
    (fun a i => originalPantsCuffParameter_injective _ _ _ ((D.pants a).simple i))
    (fun a i => originalPantsCuffParameter_injective _ _ _ (hs a i))
    (originalPantsCuffParameter_disjoint (fun a => (D.pants a).riemannSurface)
      (fun a => (D.pants a).model) (fun a => (D.pants a).kernel)
      (fun a => (D.pants a).cuff) D.reference_cuff_trace D.reference_cuffs_disjoint)
    (originalPantsCuffParameter_disjoint R M U q ht hd)
    D.referenceCoreBoundaryMap (originalPantsCoreBoundaryMap inc R M U q ht H)
    E b hEb hpair

/-- The actual reconstructed original carrier maps to the literal
finite target quotient. Its restriction on every original piece is the
given actual closed-piece map. -/
def OriginalFNRealization.descendedClosedPantsMarking :
    X ≃ₜ Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H) :=
  D.referenceFinitePantsReconstructionHomeomorph.symm.trans
    (D.closedPantsQuotientHomeomorph R M U q ht hs hd H E b hEb hpair)

theorem OriginalFNRealization.descendedClosedPantsMarking_projection
    (a : Fin (2 * g - 2)) (z : closure (D.pants a).kernel) :
    D.descendedClosedPantsMarking R M U q ht hs hd H E b hEb hpair
      ((D.pants a).projection z.val) = Quotient.mk _ ⟨a, E a z⟩ := by
  have he := D.referenceFinitePantsReconstructionHomeomorph_mk ⟨a, z⟩
  change D.closedPantsQuotientHomeomorph R M U q ht hs hd H E b hEb hpair
    (D.referenceFinitePantsReconstructionHomeomorph.symm ((D.pants a).projection z.val)) = _
  change D.referenceFinitePantsReconstructionHomeomorph (Quotient.mk _ ⟨a, z⟩) =
    (D.pants a).projection z.val at he
  rw [← he, Homeomorph.symm_apply_apply]
  rfl

/-- The original global cuff and the target intrinsic cuff are compared
by the actual reference projection and the SAME supplied piece map. -/
def OriginalFNRealization.descendedCuffTraceHomeomorph (j : Fin (3 * g - 3)) :
    range (D.cuff j).curve ≃ₜ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve :=
  (D.referenceCoreCuffGlobalHomeomorph (j, 0)).symm.trans
    ((b (j, 0)).trans (originalPantsCuffTraceHomeomorph (U (inc.copy (j, 0)).1)
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (ht _ _)))

theorem OriginalFNRealization.descendedClosedPantsMarking_cuff
    (j : Fin (3 * g - 3)) (x : range (D.cuff j).curve) :
    D.descendedClosedPantsMarking R M U q ht hs hd H E b hEb hpair x.val =
      originalGeodesicPantsQuotientCuff inc R M U q ht hs hd H j
        (D.descendedCuffTraceHomeomorph R M U q ht b j x) := by
  let z := (D.referenceCoreCuffGlobalHomeomorph (j, 0)).symm x
  have hproj : (D.pants (inc.copy (j, 0)).1).projection z.val.val = x.val := by
    rw [← D.referenceCoreCuffGlobalHomeomorph_val (j, 0) z]
    exact congrArg Subtype.val ((D.referenceCoreCuffGlobalHomeomorph (j, 0)).apply_symm_apply x)
  rw [← hproj, D.descendedClosedPantsMarking_projection, hEb]
  rfl

/-- All original cuff traces are retained by the descended map, with the
specified original global labels and no cuff permutation. -/
theorem OriginalFNRealization.descendedClosedPantsMarking_cuff_image
    (j : Fin (3 * g - 3)) :
    D.descendedClosedPantsMarking R M U q ht hs hd H E b hEb hpair '' range (D.cuff j).curve =
      range (originalGeodesicPantsQuotientCuff inc R M U q ht hs hd H j) := by
  let C := D.descendedCuffTraceHomeomorph R M U q ht b j
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨C ⟨x, hx⟩, (D.descendedClosedPantsMarking_cuff R M U q ht hs hd H E b hEb hpair j ⟨x, hx⟩).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(C.symm z).val, (C.symm z).property, ?_⟩
    rw [D.descendedClosedPantsMarking_cuff, C.apply_symm_apply]

end Target
end LowDimensionalTopology.Geometry.Teichmuller
