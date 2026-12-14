/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIndexedCuffs

/-!
# The actual global cuff incidence of indexed intrinsic pants

Given the entire actual component family and a distinct complete intrinsic
three-cuff census on each component, produce all global cuff labels, prove
that every label has exactly two indices, and construct the actual two-copy
incidence equivalence. No side-pairing or cardinality certificate is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))
  (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

/-- The original-cuff coordinate of the complete cuff census is precisely
the actual original image of that intrinsic cuff. -/
theorem geodesicCompletedCuffsByOriginalEquiv_originalImage
    (I : geodesicCompletedCuffs M L seed) :
    (W I.1).projection '' I.2.val =
      (geodesicCompletedCuffsByOriginalEquiv M L seed W hL hdis hgeo hcompact I).1.val := by
  let E := geodesicCompletedCuffsByOriginalEquiv M L seed W hL hdis hgeo hcompact
  have hforget : (⟨(E I).2.1, (E I).2.2.val⟩ : geodesicCompletedCuffs M L seed) = I := by
    change E.symm (E I) = I
    exact E.symm_apply_apply I
  have him := congrArg (fun J : geodesicCompletedCuffs M L seed =>
    (W J.1).projection '' J.2.val) hforget
  exact him.symm.trans (E I).2.2.property

variable {α : Type}
  (component : α ≃ {P : Set X // P ∈ geodesicComplementComponents L})
  (q : ∀ a : α, Fin 3 → OriginalClosedGeodesic
    (pantsNielsenExtensionModel M (component a).val (seed (component a))))
  (hq : ∀ a, Function.Injective (fun i => range (q a i).curve))
  (hcensus : ∀ a, range (fun i => range (q a i).curve) =
    {T : Set (PantsNielsenExtension M (component a).val (seed (component a))) |
      ∃ x ∈ frontier (pantsNielsenKernel M (component a).val (seed (component a))),
        connectedComponentIn (frontier (pantsNielsenKernel M (component a).val (seed (component a)))) x = T})

/-- The prescribed three-cuff census of every prescribed actual component
enumerates the complete intrinsic cuff family of the literal cut. -/
def indexedGeodesicCompletedCuffsEquiv : α × Fin 3 ≃ geodesicCompletedCuffs M L seed :=
  (Equiv.sigmaEquivProd α (Fin 3)).symm.trans
    (Equiv.sigmaCongr component fun a =>
      M.geodesicComplementIndexedCuffsEquiv L hL hgeo (component a).val (component a).property
        (seed (component a)) (W (component a)) (q a) (hq a) (hcensus a))

/-- Index all prescribed actual intrinsic cuffs by their actual original
cuff and their actual complete intrinsic copy. -/
def indexedGeodesicCuffCopiesEquiv :
    α × Fin 3 ≃ Σ T : L, geodesicCompletedCuffCopies M L seed W T.val :=
  (indexedGeodesicCompletedCuffsEquiv M L seed W hL hgeo component q hq hcensus).trans
    (geodesicCompletedCuffsByOriginalEquiv M L seed W hL hdis hgeo hcompact)

/-- The global label of each prescribed intrinsic cuff, produced from its
actual entire original projected image. -/
def indexedGeodesicCuffLabel (p : α × Fin 3) : L :=
  (indexedGeodesicCuffCopiesEquiv M L seed W hL hdis hgeo hcompact component q hq hcensus p).1

/-- The complete fibre of a global label is the complete actual intrinsic
copy family of that original cuff. -/
def indexedGeodesicCuffLabelFiberEquiv (T : L) :
    {p : α × Fin 3 // indexedGeodesicCuffLabel M L seed W hL hdis hgeo hcompact component q hq hcensus p = T} ≃
      geodesicCompletedCuffCopies M L seed W T.val :=
  (Equiv.subtypeEquiv
    (indexedGeodesicCuffCopiesEquiv M L seed W hL hdis hgeo hcompact component q hq hcensus)
      (fun _p => Iff.rfl)).trans (Equiv.sigmaSubtype T)

/-- Exactly two of the complete prescribed intrinsic cuff indices have
each global original cuff label. -/
theorem indexedGeodesicCuffLabel_fiber_card_eq_two (T : L) :
    Nat.card {p : α × Fin 3 //
      indexedGeodesicCuffLabel M L seed W hL hdis hgeo hcompact component q hq hcensus p = T} = 2 := by
  rw [Nat.card_congr
    (indexedGeodesicCuffLabelFiberEquiv M L seed W hL hdis hgeo hcompact component q hq hcensus T)]
  exact geodesicCompletedCuffCopies_card_eq_two M L seed W hL hdis hgeo hcompact T.val T.property

/-- The actual two-copy incidence equivalence. It is derived from the
complete original cut, including self-glued cuff copies. -/
def indexedGeodesicCuffCopyEquiv : L × Fin 2 ≃ α × Fin 3 :=
  (Equiv.sigmaEquivProd L (Fin 2)).symm.trans
    ((Equiv.sigmaCongrRight fun T : L =>
      (geodesicCompletedCuffCopiesEquivFinTwo M L seed W hL hdis hgeo hcompact T.val T.property).symm).trans
        (indexedGeodesicCuffCopiesEquiv M L seed W hL hdis hgeo hcompact component q hq hcensus).symm)

/-- Each produced incident copy has exactly the prescribed original
global cuff as its actual label. -/
theorem indexedGeodesicCuffLabel_copy (T : L) (k : Fin 2) :
    indexedGeodesicCuffLabel M L seed W hL hdis hgeo hcompact component q hq hcensus
      (indexedGeodesicCuffCopyEquiv M L seed W hL hdis hgeo hcompact component q hq hcensus (T, k)) = T := by
  let E := indexedGeodesicCuffCopiesEquiv M L seed W hL hdis hgeo hcompact component q hq hcensus
  change (E (E.symm ⟨T,
    (geodesicCompletedCuffCopiesEquivFinTwo M L seed W hL hdis hgeo hcompact T.val T.property).symm k⟩)).1 = T
  rw [E.apply_symm_apply]

/-- The label is precisely the original projection of the specified
entire intrinsic geodesic trace, on the unchanged own-kernel extension. -/
theorem indexedGeodesicCuffLabel_projection_image (p : α × Fin 3) :
    pantsNielsenExtensionProjection M (component p.1).val (seed (component p.1)) '' range (q p.1 p.2).curve =
      (indexedGeodesicCuffLabel M L seed W hL hdis hgeo hcompact component q hq hcensus p).val := by
  have hproj := M.geodesicComplementIndexedCuffsEquiv_projection_image L hL hgeo
    (component p.1).val (component p.1).property (seed (component p.1)) (W (component p.1))
    (q p.1) (hq p.1) (hcensus p.1) p.2
  have hlabel := geodesicCompletedCuffsByOriginalEquiv_originalImage M L seed W hL hdis hgeo hcompact
    (indexedGeodesicCompletedCuffsEquiv M L seed W hL hgeo component q hq hcensus p)
  exact hproj.symm.trans hlabel

end LowDimensionalTopology.Geometry.Surfaces
