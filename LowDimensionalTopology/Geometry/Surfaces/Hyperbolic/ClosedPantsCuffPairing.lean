/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryIncidence
public import Mathlib.Data.Fintype.EquivFin

/-!
# The actual two intrinsic cuff copies and their gluing homeomorphism

Every prescribed original cuff has exactly two complete intrinsic copies.
Enumerate those actual copies and use their actual original projections to
produce the homeomorphism between them. The two copy indices remain distinct
when both belong to the same completed component.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))
  (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

/-- The complete actual cuff-copy fibre has exactly two indices. The
enumeration is an output of the genuine two-side census. -/
def geodesicCompletedCuffCopiesEquivFinTwo (T : Set X) (hT : T ∈ L) :
    geodesicCompletedCuffCopies M L seed W T ≃ Fin 2 := by
  let hcard := geodesicCompletedCuffCopies_card_eq_two M L seed W hL hdis hgeo hcompact T hT
  let : Finite (geodesicCompletedCuffCopies M L seed W T) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let : Fintype (geodesicCompletedCuffCopies M L seed W T) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hcard)

include hL hdis hgeo hcompact

/-- Each actual intrinsic cuff copy identifies homeomorphically with its
prescribed original target, by precisely its original completion projection. -/
theorem geodesicCompletedCuffCopy_exists_projection_homeomorph
    (T : Set X) (I : geodesicCompletedCuffCopies M L seed W T) :
    ∃ e : I.2.val.val ≃ₜ T, ∀ a : I.2.val.val, (e a).val = (W I.1).projection a.val := by
  obtain ⟨S, _hS, e, he⟩ := M.geodesicComplementCut_cuff_projection_homeomorph L hL hdis hgeo
    I.1.val I.1.property (seed I.1) (hcompact I.1) (W I.1) I.2.val.val I.2.val.property
  have him : (W I.1).projection '' I.2.val.val = S := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← he ⟨a, ha⟩]
      exact (e ⟨a, ha⟩).property
    · intro hx
      let a := e.symm ⟨x, hx⟩
      refine ⟨a.val, a.property, ?_⟩
      rw [← he a]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hST : S = T := him.symm.trans I.2.property
  exact ⟨e.trans (Homeomorph.setCongr hST), he⟩

/-- The actual projection homeomorphism of a complete intrinsic cuff copy. -/
def geodesicCompletedCuffCopyProjectionHomeomorph
    (T : Set X) (I : geodesicCompletedCuffCopies M L seed W T) : I.2.val.val ≃ₜ T :=
  (geodesicCompletedCuffCopy_exists_projection_homeomorph M L seed W hL hdis hgeo hcompact T I).choose

/-- The chosen cuff homeomorphism has exactly the original projection as
its underlying point map. -/
theorem geodesicCompletedCuffCopyProjectionHomeomorph_coe
    (T : Set X) (I : geodesicCompletedCuffCopies M L seed W T) (a : I.2.val.val) :
    (geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T I a).val =
      (W I.1).projection a.val :=
  (geodesicCompletedCuffCopy_exists_projection_homeomorph M L seed W hL hdis hgeo hcompact T I).choose_spec a

/-- One of the two actual intrinsic cuff copies over a prescribed
original cuff, retaining its actual component and intrinsic cuff. -/
def geodesicCompletedCuffAtSide (T : Set X) (hT : T ∈ L) (s : Fin 2) :
    geodesicCompletedCuffCopies M L seed W T :=
  (geodesicCompletedCuffCopiesEquivFinTwo M L seed W hL hdis hgeo hcompact T hT).symm s

/-- The two intrinsic sides are distinct actual cuff-copy indices, also
for a cuff whose two sides lie in the same original component. -/
theorem geodesicCompletedCuffAtSide_zero_ne_one (T : Set X) (hT : T ∈ L) :
    geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 0 ≠
      geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 1 := by
  intro h
  have he := (geodesicCompletedCuffCopiesEquivFinTwo M L seed W hL hdis hgeo hcompact T hT).symm.injective h
  exact Fin.zero_ne_one he

/-- The actual cuff-pair gluing map uses the two unchanged original
projections. No auxiliary boundary identification is supplied. -/
def geodesicCompletedCuffPairHomeomorph (T : Set X) (hT : T ∈ L) :
    (geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 0).2.val.val ≃ₜ
      (geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 1).2.val.val :=
  (geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T
    (geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 0)).trans
      (geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T
        (geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 1)).symm

/-- Glued points have precisely the same original ambient projection. -/
theorem geodesicCompletedCuffPairHomeomorph_projection
    (T : Set X) (hT : T ∈ L)
    (a : (geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 0).2.val.val) :
    (W (geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 1).1).projection
      (geodesicCompletedCuffPairHomeomorph M L seed W hL hdis hgeo hcompact T hT a).val =
      (W (geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 0).1).projection a.val := by
  let I := geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 0
  let J := geodesicCompletedCuffAtSide M L seed W hL hdis hgeo hcompact T hT 1
  let e := geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T I
  let f := geodesicCompletedCuffCopyProjectionHomeomorph M L seed W hL hdis hgeo hcompact T J
  change (W J.1).projection (f.symm (e a)).val = (W I.1).projection a.val
  calc
    _ = (f (f.symm (e a))).val :=
      (geodesicCompletedCuffCopyProjectionHomeomorph_coe M L seed W hL hdis hgeo hcompact T J _).symm
    _ = (e a).val := congrArg Subtype.val (f.apply_symm_apply (e a))
    _ = _ := geodesicCompletedCuffCopyProjectionHomeomorph_coe M L seed W hL hdis hgeo hcompact T I a

end LowDimensionalTopology.Geometry.Surfaces
