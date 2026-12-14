/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGeodesicPantsQuotient
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompletedCutFibres
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCopyPoints
public import Mathlib.Topology.Homeomorph.Quotient

/-! The original reference is the same finite cuff quotient of its actual
closed intrinsic kernels. The literal cuff pairings are constructed from
the original projections, and their setoid is proved to equal its kernel.
This is a topological reconstruction, without a smoothing assertion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Any map agreeing on the actual supplied cuff homeomorphisms agrees
on the entire explicit finite-pants equivalence relation. -/
theorem finitePantsGluing_factors
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {B X : Type*} [TopologicalSpace B] [CompactSpace B]
    (Core : Fin (2 * g - 2) → Type*) [∀ a, TopologicalSpace (Core a)] [∀ a, T2Space (Core a)]
    (β : ∀ a, Fin 3 → C(B, Core a)) (hβ : ∀ a i, Function.Injective (β a i))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (β a i)) (range (β a k))))
    (H : ∀ j : Fin (3 * g - 3), range (β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) ≃ₜ
      range (β (inc.copy (j, 1)).1 (inc.copy (j, 1)).2))
    (p : (Σ a, Core a) → X)
    (hp : ∀ j (z : range (β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)),
      p ⟨(inc.copy (j, 0)).1, z.val⟩ = p ⟨(inc.copy (j, 1)).1, (H j z).val⟩) :
    ∀ x y, (finitePantsGluingSetoid inc Core β hβ hdis H).r x y → p x = p y := by
  let f := finitePants_pairEmbedding inc Core β hβ H
  have hstep (j : Fin (3 * g - 3)) (t : B) : p (f (j, 0) t) = p (f (j, 1) t) := by
    let e₀ := finitePants_cuffParameterHomeomorph Core β hβ
      (inc.copy (j, 0)).1 (inc.copy (j, 0)).2
    let e₁ := finitePants_cuffParameterHomeomorph Core β hβ
      (inc.copy (j, 1)).1 (inc.copy (j, 1)).2
    have h₁ : f (j, 1) t =
        (⟨(inc.copy (j, 1)).1, (H j (e₀ t)).val⟩ : Σ a, Core a) := by
      change (⟨(inc.copy (j, 1)).1, (e₁ (e₁.symm (H j (e₀ t)))).val⟩ : Σ a, Core a) = _
      rw [e₁.apply_symm_apply]
    rw [h₁]
    exact hp j (e₀ t)
  intro x y hxy
  change x = y ∨ ∃ s t, x = f s t ∧ y = f (finitePants_otherSide s) t at hxy
  rcases hxy with rfl | ⟨⟨j, c⟩, t, rfl, rfl⟩
  · rfl
  · have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with rfl | rfl
    · simpa only [finitePants_otherSide, Equiv.swap_apply_left] using hstep j t
    · simpa only [finitePants_otherSide, Equiv.swap_apply_right] using (hstep j t).symm

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- The original projection on one actual intrinsic cuff, with the global
cuff label recovered from the SAME incidence equivalence. -/
def OriginalFNRealization.copyCuffProjectionHomeomorph (D : OriginalFNRealization M inc)
    (s : Fin (3 * g - 3) × Fin 2) :
    range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve ≃ₜ range (D.cuff s.1).curve := by
  have hj : (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1 = s.1 :=
    congrArg Prod.fst (inc.copy.symm_apply_apply s)
  exact ((D.pants (inc.copy s).1).cuffMap (inc.copy s).2).trans
    (Homeomorph.setCongr (congrArg (fun j => range (D.cuff j).curve) hj))

theorem OriginalFNRealization.copyCuffProjectionHomeomorph_val (D : OriginalFNRealization M inc)
    (s : Fin (3 * g - 3) × Fin 2)
    (z : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve) :
    (D.copyCuffProjectionHomeomorph s z).val = (D.pants (inc.copy s).1).projection z.val :=
  (D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 z

/-- Pair the two literal intrinsic cuff traces by equality of their
original projected points. Distinct labels in a self-gluing are retained. -/
def OriginalFNRealization.referenceCuffBoundaryMap (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) :
    range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve ≃ₜ
      range ((D.pants (inc.copy (j, 1)).1).cuff (inc.copy (j, 1)).2).curve :=
  (D.copyCuffProjectionHomeomorph (j, 0)).trans (D.copyCuffProjectionHomeomorph (j, 1)).symm

theorem OriginalFNRealization.referenceCuffBoundaryMap_projection
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (z : range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve) :
    (D.pants (inc.copy (j, 1)).1).projection (D.referenceCuffBoundaryMap j z).val =
      (D.pants (inc.copy (j, 0)).1).projection z.val := by
  have h := congrArg Subtype.val
    ((D.copyCuffProjectionHomeomorph (j, 1)).apply_symm_apply
      (D.copyCuffProjectionHomeomorph (j, 0) z))
  rw [D.copyCuffProjectionHomeomorph_val, D.copyCuffProjectionHomeomorph_val] at h
  exact h

theorem OriginalFNRealization.reference_cuff_trace (D : OriginalFNRealization M inc)
    (a : Fin (2 * g - 2)) (i : Fin 3) :
    range ((D.pants a).cuff i).curve ⊆ closure (D.pants a).kernel := by
  intro z hz
  apply frontier_subset_closure
  rw [(D.pants a).frontier_eq_iUnion_cuff]
  exact mem_iUnion.mpr ⟨i, hz⟩

theorem OriginalFNRealization.reference_cuffs_disjoint (D : OriginalFNRealization M inc)
    (a : Fin (2 * g - 2)) : Pairwise (fun i k : Fin 3 =>
      Disjoint (range ((D.pants a).cuff i).curve) (range ((D.pants a).cuff k).curve)) := by
  intro i k hik
  apply disjoint_left.mpr
  intro z hi hk
  exact hik ((D.pants a).cuff_index_eq_of_common_point hi hk)

/-- The literal original-period parameters in each actual closed kernel. -/
def OriginalFNRealization.referenceCuffParameter (D : OriginalFNRealization M inc)
    (a : Fin (2 * g - 2)) (i : Fin 3) : C(AddCircle (1 : ℝ), closure (D.pants a).kernel) :=
  originalPantsCuffParameter _ ((D.pants a).cuff i) (D.reference_cuff_trace a i)

/-- The same original cuff pairing in the closed-kernel trace subspaces. -/
def OriginalFNRealization.referenceCoreBoundaryMap (D : OriginalFNRealization M inc) :
    ∀ j : Fin (3 * g - 3),
      range (D.referenceCuffParameter (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) ≃ₜ
      range (D.referenceCuffParameter (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) :=
  originalPantsCoreBoundaryMap inc (fun a => (D.pants a).riemannSurface)
    (fun a => (D.pants a).model) (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
    D.reference_cuff_trace D.referenceCuffBoundaryMap

/-- The actual finite-pants setoid on the original disjoint completed cut. -/
def OriginalFNRealization.referenceFinitePantsSetoid (D : OriginalFNRealization M inc) :
    Setoid D.CompletedCut :=
  originalGeodesicPantsGluingSetoid inc (fun a => (D.pants a).riemannSurface)
    (fun a => (D.pants a).model) (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
    D.reference_cuff_trace (fun a => (D.pants a).simple) D.reference_cuffs_disjoint
    D.referenceCuffBoundaryMap

set_option maxHeartbeats 800000 in
theorem OriginalFNRealization.referenceFinitePantsSetoid_projects
    (D : OriginalFNRealization M inc) (x y : D.CompletedCut)
    (hxy : D.referenceFinitePantsSetoid.r x y) :
    D.completedCutProjection x = D.completedCutProjection y := by
  let (a : Fin (2 * g - 2)) : T2Space (D.pants a).Extension := (D.pants a).riemannSurface.t2Space
  apply finitePantsGluing_factors inc (fun a => closure (D.pants a).kernel)
    D.referenceCuffParameter
    (fun a i => originalPantsCuffParameter_injective _ _ _ ((D.pants a).simple i))
    (originalPantsCuffParameter_disjoint (fun a => (D.pants a).riemannSurface)
      (fun a => (D.pants a).model) (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
      D.reference_cuff_trace D.reference_cuffs_disjoint)
    D.referenceCoreBoundaryMap D.completedCutProjection ?_ x y hxy
  intro j z
  let e₀ := originalPantsCuffTraceHomeomorph (D.pants (inc.copy (j, 0)).1).kernel
    ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2) (D.reference_cuff_trace _ _)
  let e₁ := originalPantsCuffTraceHomeomorph (D.pants (inc.copy (j, 1)).1).kernel
    ((D.pants (inc.copy (j, 1)).1).cuff (inc.copy (j, 1)).2) (D.reference_cuff_trace _ _)
  have he : (D.referenceCoreBoundaryMap j z).val.val =
      (D.referenceCuffBoundaryMap j (e₀ z)).val := by
    change (e₁.symm (D.referenceCuffBoundaryMap j (e₀ z))).val.val = _
    exact congrArg Subtype.val (e₁.apply_symm_apply _)
  change (D.pants (inc.copy (j, 0)).1).projection z.val.val =
    (D.pants (inc.copy (j, 1)).1).projection (D.referenceCoreBoundaryMap j z).val.val
  rw [he]
  exact (D.referenceCuffBoundaryMap_projection j (e₀ z)).symm

/-- The same actual copy point in the literal completed disjoint union. -/
def OriginalFNRealization.completedCopyPoint (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (z : range (D.cuff j).curve) (c : Fin 2) : D.CompletedCut :=
  ⟨(D.copyPointOver j z c).1,
    ⟨(D.copyPointOver j z c).2.val.val, frontier_subset_closure (D.copyPointOver j z c).2.val.property⟩⟩

theorem OriginalFNRealization.completedCopyPoint_eq (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (z : range (D.cuff j).curve) (c : Fin 2) :
    D.completedCopyPoint j z c =
      ⟨(inc.copy (j, c)).1,
        ⟨((D.copyCuffProjectionHomeomorph (j, c)).symm z).val,
          D.reference_cuff_trace _ _ ((D.copyCuffProjectionHomeomorph (j, c)).symm z).property⟩⟩ := rfl

/-- Every completed point projecting to the specified global cuff point
is one of the two actual labelled copies of that SAME cuff point. -/
theorem OriginalFNRealization.completedCopyPoint_surjective_fiber
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (z : range (D.cuff j).curve)
    (x : D.CompletedCut) (hx : D.completedCutProjection x = z.val) :
    ∃ c, D.completedCopyPoint j z c = x := by
  have hcut : D.completedCutProjection x ∈ ⋃₀ range (fun k => range (D.cuff k).curve) :=
    mem_sUnion.mpr ⟨range (D.cuff j).curve, mem_range_self j, hx.symm ▸ z.property⟩
  let y : originalFNCuffIntrinsicFiber D j z :=
    ⟨x.1, ⟨⟨x.2.val, (D.completedPoint_frontier_iff_on_cut x.1 x.2).mpr hcut⟩, hx⟩⟩
  obtain ⟨c, hc⟩ := D.copyPointOver_surjective j z y
  refine ⟨c, ?_⟩
  let intoCut := fun p : originalFNCuffIntrinsicFiber D j z =>
    (⟨p.1, ⟨p.2.val.val, frontier_subset_closure p.2.val.property⟩⟩ : D.CompletedCut)
  exact congrArg intoCut hc

/-- The finite cuff relation identifies the two original actual copies,
using exactly the original projected boundary homeomorphisms. -/
theorem OriginalFNRealization.reference_copies_quotient_eq
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (z : range (D.cuff j).curve) :
    Quotient.mk D.referenceFinitePantsSetoid (D.completedCopyPoint j z 0) =
      Quotient.mk D.referenceFinitePantsSetoid (D.completedCopyPoint j z 1) := by
  let e₀ := D.copyCuffProjectionHomeomorph (j, 0)
  let e₁ := D.copyCuffProjectionHomeomorph (j, 1)
  have hp := originalGeodesicPantsGluing_pairs_boundary inc (fun a => (D.pants a).riemannSurface)
    (fun a => (D.pants a).model) (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
    D.reference_cuff_trace (fun a => (D.pants a).simple) D.reference_cuffs_disjoint
    D.referenceCuffBoundaryMap j (e₀.symm z)
  have he : D.copyCuffProjectionHomeomorph (j, 0) (e₀.symm z) = z := e₀.apply_symm_apply z
  rw [D.completedCopyPoint_eq, D.completedCopyPoint_eq]
  simpa only [OriginalFNRealization.referenceFinitePantsSetoid,
    OriginalFNRealization.referenceCuffBoundaryMap, Homeomorph.trans_apply,
    he] using hp

set_option maxHeartbeats 800000 in
/-- Equality of original projected points is exactly the literal finite
cuff pairing relation, including self-glued cuff copies. -/
theorem OriginalFNRealization.referenceFinitePantsSetoid_iff_projection_eq
    (D : OriginalFNRealization M inc) (x y : D.CompletedCut) :
    D.referenceFinitePantsSetoid.r x y ↔ D.completedCutProjection x = D.completedCutProjection y := by
  refine ⟨D.referenceFinitePantsSetoid_projects x y, ?_⟩
  intro hxy
  by_cases hx : D.completedCutProjection x ∈ ⋃₀ range (fun k => range (D.cuff k).curve)
  · obtain ⟨C, ⟨j, rfl⟩, hxj⟩ := hx
    let z : range (D.cuff j).curve := ⟨D.completedCutProjection x, hxj⟩
    obtain ⟨c, hc⟩ := D.completedCopyPoint_surjective_fiber j z x rfl
    obtain ⟨d, hd⟩ := D.completedCopyPoint_surjective_fiber j z y hxy.symm
    apply Quotient.exact
    rw [← hc, ← hd]
    fin_cases c <;> fin_cases d
    · rfl
    · exact D.reference_copies_quotient_eq j z
    · exact (D.reference_copies_quotient_eq j z).symm
    · rfl
  · have he : x = y := D.completedCutProjection_injective_off_cut x y hx hxy
    cases he
    exact D.referenceFinitePantsSetoid.iseqv.1 x

/-- The actual finite setoid equals the kernel of the unchanged original
completed-cut projection. Neither direction is supplied as a certificate. -/
theorem OriginalFNRealization.referenceFinitePantsSetoid_eq_ker
    (D : OriginalFNRealization M inc) :
    D.referenceFinitePantsSetoid = Setoid.ker D.completedCutProjection := by
  apply Setoid.ext
  exact D.referenceFinitePantsSetoid_iff_projection_eq

/-- The original reference carrier is the SAME finite pants quotient of
its literal compact intrinsic kernels. This is an actual topological
reconstruction with no new marking or arbitrary-gluing premise. -/
def OriginalFNRealization.referenceFinitePantsReconstructionHomeomorph
    (D : OriginalFNRealization M inc) : Quotient D.referenceFinitePantsSetoid ≃ₜ X :=
  (Homeomorph.Quotient.congrRight (D.referenceFinitePantsSetoid_iff_projection_eq)).trans
    D.completedCutReconstructionHomeomorph

/-- The reconstruction uses each original intrinsic projection pointwise. -/
theorem OriginalFNRealization.referenceFinitePantsReconstructionHomeomorph_mk
    (D : OriginalFNRealization M inc) (x : D.CompletedCut) :
    D.referenceFinitePantsReconstructionHomeomorph (Quotient.mk _ x) = D.completedCutProjection x := rfl

end LowDimensionalTopology.Geometry.Teichmuller
