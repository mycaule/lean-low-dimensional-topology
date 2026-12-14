/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ClosedPantsBoundaryCensus
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIndexedCuffs
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsGlobalEuler
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsOriginalEuler
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsPantsEuler

/-!
# Exact original closed cut cardinalities once its actual pieces are pants

The actual original Euler characteristic equals the sum over all actual
pieces, each of which contributes `-1`. The complete intrinsic cuff census
contributes exactly three cuffs per actual pants piece and exactly two
copies per original curve. This proves `2g-2` actual components and `3g-3`
actual curves for the unchanged original family. Recognizing the pieces of
an arbitrary maximal family as pants remains a separate geometric theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

/-- If an actual original cut component is pants, all and only the cuffs
of its same literal completion are exactly three intrinsic circles. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_pants_cuffs_ncard_eq_three
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) (hpants : IsHyperbolicPairOfPants M P) :
    (GraphMinor.Surface.cuffs (HubbardCut M P s)).ncard = 3 := by
  have he := Nat.card_congr (M.geodesicComplementCutCuffKernelEquiv L hL hgeo P hP s W)
  simpa only [Nat.card_coe_set_eq] using he.trans
    (pantsOriginalKernel_frontierComponents_ncard M P s hpants)

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

/-- Exact cardinalities of the same entire original geodesic family and
its complete actual complement components, using actual pants recognition
and the produced topological Euler and two-sided boundary identities. -/
theorem original_closed_geodesicCut_cardinalities_of_pants
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L)
    (hpants : ∀ P ∈ geodesicComplementComponents L, IsHyperbolicPairOfPants M P) :
    L.Finite ∧ (geodesicComplementComponents L).Finite ∧
      L.ncard = 3 * g - 3 ∧ (geodesicComplementComponents L).ncard = 2 * g - 2 := by
  classical
  let := R.compactSpace
  let := R.positiveGenus_finiteCWType (by omega) hgenus
  have hfin := original_simpleGeodesicFamily_finite R hg hgenus hL
  have hcfin := original_closed_geodesicComplementComponents_finite R hg hgenus hL
  let : Fintype {P : Set X // P ∈ geodesicComplementComponents L} := hcfin.fintype
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
    M.geodesicComplement_finiteCWType L hfin hL.2 hL.1 P.val P.property isClosed_closure.isCompact
  have hsum := M.geodesicCut_eulerChar_eq_sum L hfin hL.2 hL.1
    (fun _P => isClosed_closure.isCompact)
  have hpiece (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      TauCeti.eulerChar P.val = -1 :=
    M.geodesicComplement_pants_eulerChar L hfin hL.2 hL.1 P.val P.property
      (hpants P.val P.property)
  change TauCeti.eulerChar X =
    ∑ P : {P : Set X // P ∈ geodesicComplementComponents L}, TauCeti.eulerChar P.val at hsum
  rw [R.positiveGenus_eulerChar (by omega) hgenus] at hsum
  simp only [hpiece, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hsum
  have hpieces : (geodesicComplementComponents L).ncard = 2 * g - 2 := by omega
  have hthree (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      (GraphMinor.Surface.cuffs
        (HubbardCut M P.val (geodesicComplementComponentSeed M L P))).ncard = 3 :=
    M.geodesicComplementCut_pants_cuffs_ncard_eq_three L hfin hL.1 P.val P.property
      (geodesicComplementComponentSeed M L P)
      (originalClosedGeodesicCutCompletions R hg hgenus hL P) (hpants P.val P.property)
  have hinc := original_closed_geodesicCut_three_cuff_relation R hg hgenus hL hthree
  exact ⟨hfin, hcfin, by omega, hpieces⟩

end LowDimensionalTopology.Geometry.Teichmuller
