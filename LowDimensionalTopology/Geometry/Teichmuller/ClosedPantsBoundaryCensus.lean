/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryIncidence
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsClosedCut

/-!
# The exact intrinsic boundary census on the original closed surface

For the entire original simple geodesic family, produce one genuine literal
Hubbard completion for every actual complement component. The entire family
has exactly two intrinsic cuffs over each original cuff and hence twice as
many intrinsic cuffs in total. All finiteness and compactness inputs of the
general cut theorems follow from the given closed surface and genus.

These statements also apply to every original maximal decomposing system,
without replacing its family or supplying a reference decomposition.
Recognizing each completed piece as a three-cuffed genus-zero surface remains
separate from this boundary incidence argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
  {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}

/-- A genuine metric completion of every actual cut component, with a seed
produced from that component rather than supplied by the caller. -/
def originalClosedGeodesicCutCompletions (hL : IsSimpleGeodesicFamily M L) :
    ∀ P : {P : Set X // P ∈ geodesicComplementComponents L},
      HubbardCutCompletion M P.val (geodesicComplementComponentSeed M L P) :=
  fun P => originalClosedGeodesicCutCompletion R hg hgenus hL P.val P.property
    (geodesicComplementComponentSeed M L P)

include hg hgenus

/-- Every point of the original cut has exactly two preimages among all
produced literal completed components. -/
theorem original_closed_geodesicCutFiber_card_eq_two
    (hL : IsSimpleGeodesicFamily M L) (x : X) (hx : x ∈ ⋃₀ L) :
    Nat.card (geodesicCompletedCutFiber M L (geodesicComplementComponentSeed M L)
      (originalClosedGeodesicCutCompletions R hg hgenus hL) x) = 2 :=
  geodesicCompletedCutFiber_card_eq_two M L (geodesicComplementComponentSeed M L)
    (originalClosedGeodesicCutCompletions R hg hgenus hL)
    (original_simpleGeodesicFamily_finite R hg hgenus hL) hL.2 hL.1 x hx

/-- Each original cuff has exactly two intrinsic cuff copies in the full
actual completed cut, including two cuffs belonging to the same piece. -/
theorem original_closed_geodesicCutCuffCopies_card_eq_two
    (hL : IsSimpleGeodesicFamily M L) (T : Set X) (hT : T ∈ L) :
    Nat.card (geodesicCompletedCuffCopies M L (geodesicComplementComponentSeed M L)
      (originalClosedGeodesicCutCompletions R hg hgenus hL) T) = 2 := by
  let := R.compactSpace
  exact geodesicCompletedCuffCopies_card_eq_two M L (geodesicComplementComponentSeed M L)
    (originalClosedGeodesicCutCompletions R hg hgenus hL)
    (original_simpleGeodesicFamily_finite R hg hgenus hL) hL.2 hL.1
    (fun _P => isClosed_closure.isCompact) T hT

/-- The full intrinsic boundary census of the original closed cut has
cardinality twice that of its actual geodesic family. -/
theorem original_closed_geodesicCutCuffs_card_eq_twice
    (hL : IsSimpleGeodesicFamily M L) :
    Nat.card (geodesicCompletedCuffs M L (geodesicComplementComponentSeed M L)) = 2 * L.ncard := by
  let := R.compactSpace
  exact geodesicCompletedCuffs_card_eq_twice M L (geodesicComplementComponentSeed M L)
    (originalClosedGeodesicCutCompletions R hg hgenus hL)
    (original_simpleGeodesicFamily_finite R hg hgenus hL) hL.2 hL.1
    (fun _P => isClosed_closure.isCompact)

/-- Every actual intrinsic cuff of every completed component projects
homeomorphically onto one original cuff. This is a complete intrinsic census,
not an enumeration of some selected boundary curves. -/
theorem original_closed_geodesicCut_cuff_projection_homeomorph
    (hL : IsSimpleGeodesicFamily M L)
    (P : {P : Set X // P ∈ geodesicComplementComponents L})
    (C : Set (HubbardCut M P.val (geodesicComplementComponentSeed M L P)))
    (hC : C ∈ GraphMinor.Surface.cuffs
      (HubbardCut M P.val (geodesicComplementComponentSeed M L P))) :
    ∃ T ∈ L, ∃ e : C ≃ₜ T,
      ∀ a : C, (e a).val =
        (originalClosedGeodesicCutCompletions R hg hgenus hL P).projection a.val := by
  let := R.compactSpace
  obtain ⟨T, hT, e, he⟩ := M.geodesicComplementCut_cuff_projection_homeomorph L
    (original_simpleGeodesicFamily_finite R hg hgenus hL) hL.2 hL.1 P.val P.property
    (geodesicComplementComponentSeed M L P) isClosed_closure.isCompact
    (originalClosedGeodesicCutCompletions R hg hgenus hL P) C hC
  exact ⟨T, hT, e, fun a => he a⟩

/-- If all the actual completed pieces have three intrinsic cuffs, the
original family and complete component family satisfy the exact incidence
identity `3 * number_of_pieces = 2 * number_of_cuffs`. -/
theorem original_closed_geodesicCut_three_cuff_relation
    (hL : IsSimpleGeodesicFamily M L)
    (hthree : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L},
      (GraphMinor.Surface.cuffs
        (HubbardCut M P.val (geodesicComplementComponentSeed M L P))).ncard = 3) :
    3 * (geodesicComplementComponents L).ncard = 2 * L.ncard := by
  classical
  let := R.compactSpace
  let : Fintype {P : Set X // P ∈ geodesicComplementComponents L} :=
    (original_closed_geodesicComplementComponents_finite R hg hgenus hL).fintype
  have hsum := geodesicCompletedCuff_sum_eq_twice M L (geodesicComplementComponentSeed M L)
    (originalClosedGeodesicCutCompletions R hg hgenus hL)
    (original_simpleGeodesicFamily_finite R hg hgenus hL) hL.2 hL.1
    (fun _P => isClosed_closure.isCompact)
  simpa only [hthree, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.mul_comm] using hsum

end LowDimensionalTopology.Geometry.Teichmuller
