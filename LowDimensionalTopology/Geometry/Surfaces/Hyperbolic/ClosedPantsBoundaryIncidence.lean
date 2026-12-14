/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCutFiber
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The full intrinsic boundary incidence census of an actual original cut

Every original cut point has exactly two preimages in the disjoint union of
the literal completed cuts. Each entire intrinsic cuff projects
homeomorphically onto one prescribed original cuff, so every original cuff
occurs exactly twice among all intrinsic cuffs. This retains self-gluing and
counts the complete actual component and boundary families.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

/-- The actual projection of every genuine literal completion is its
closed-kernel projection, pointwise on the whole unchanged carrier. -/
theorem HubbardCutCompletion.projection_eq_kernelProjection
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) (a : HubbardCut M P s) :
    W.projection a = pantsNielsenExtensionProjection M P s
      (hubbardCutClosedKernelHomeomorph M P s a).val := by
  obtain ⟨u, rfl⟩ := hubbardCutProjection_surjective M P s a
  rw [W.projection_lift, hubbardCutClosedKernelHomeomorph_projection,
    pantsNielsenExtensionProjection_discCover]

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))

/-- The fibre of the original point in the disjoint union of all literal
Hubbard completions of the entire actual cut. -/
def geodesicCompletedCutFiber (x : X) : Type :=
  Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
    {a : HubbardCut M P.val (seed P) // (W P).projection a = x}

/-- The literal completed fibre and the genuine closed-kernel fibre agree
through the actual original closed-kernel homeomorphisms. -/
def geodesicCompletedCutFiberKernelEquiv (u : extendedUnitDisc) :
    geodesicCompletedCutFiber M L seed W (M.discCover u) ≃ geodesicClosedKernelFiber M L seed u :=
  Equiv.sigmaCongrRight fun P =>
    Equiv.subtypeEquiv (hubbardCutClosedKernelHomeomorph M P.val (seed P)).toEquiv
      (fun a => by
        rw [HubbardCutCompletion.projection_eq_kernelProjection M P.val (seed P) (W P) a]
        rfl)

/-- Every actual original cut point has exactly two preimages among all
literal completed pieces. No side labels or incidence counts are inputs. -/
theorem geodesicCompletedCutFiber_card_eq_two
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (x : X) (hx : x ∈ ⋃₀ L) : Nat.card (geodesicCompletedCutFiber M L seed W x) = 2 := by
  obtain ⟨u, rfl⟩ := M.discCover_surjective x
  rw [Nat.card_congr (geodesicCompletedCutFiberKernelEquiv M L seed W u)]
  exact geodesicClosedKernelFiber_card_eq_two M L seed hL hdis hgeo u hx

/-- All intrinsic cuff copies of the entire actual cut, with their actual
complement component retained in the index. -/
def geodesicCompletedCuffs : Type :=
  Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
    {C : Set (HubbardCut M P.val (seed P)) // C ∈ GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))}

/-- The complete intrinsic cuff-copy family projecting onto a prescribed
original curve image. Multiple sides of one piece are kept as distinct cuffs. -/
def geodesicCompletedCuffCopies (T : Set X) : Type :=
  Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
    {C : {C : Set (HubbardCut M P.val (seed P)) //
      C ∈ GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))} //
        (W P).projection '' C.val = T}

/-- Inside one actual piece, a point over a prescribed original cuff is
equivalent to an entire intrinsic cuff copy over that curve. The actual cuff
projection is a homeomorphism, so neither points nor cuffs are overcounted. -/
def geodesicCompletedPieceFiberCuffEquiv
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : {P : Set X // P ∈ geodesicComplementComponents L})
    (hcompact : IsCompact (closure P.val))
    (T : Set X) (hTL : T ∈ L) (x : X) (hxT : x ∈ T) :
    {a : HubbardCut M P.val (seed P) // (W P).projection a = x} ≃
      {C : {C : Set (HubbardCut M P.val (seed P)) //
        C ∈ GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))} //
          (W P).projection '' C.val = T} := by
  classical
  let B := GraphMinor.Surface.bd (HubbardCut M P.val (seed P))
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  have hxcut : x ∈ ⋃₀ L := mem_sUnion.mpr ⟨T, hTL, hxT⟩
  have hbd (a : HubbardCut M P.val (seed P)) (ha : (W P).projection a = x) : a ∈ B := by
    rw [show B = GraphMinor.Surface.bd (HubbardCut M P.val (seed P)) from rfl,
      M.geodesicComplementCut_boundary_eq L hL hgeo' P.val P.property (seed P) (W P)]
    rintro ⟨p, hp⟩
    have hpx : p.val = x := ((W P).projection_inclusion p).symm.trans
      ((congrArg (W P).projection hp).trans ha)
    obtain ⟨y, _hy, hyP⟩ := P.property
    exact connectedComponentIn_subset (⋃₀ L)ᶜ y (hyP.symm ▸ (hpx ▸ p.property)) hxcut
  have hCmem (a : HubbardCut M P.val (seed P)) (ha : (W P).projection a = x) :
      connectedComponentIn B a ∈ GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P)) :=
    ⟨a, hbd a ha, rfl⟩
  have hCimage (a : HubbardCut M P.val (seed P)) (ha : (W P).projection a = x) :
      (W P).projection '' connectedComponentIn B a = T := by
    have hproj := M.geodesicComplementCut_cuff_projection_bijOn L hL hdis hgeo P.val P.property
      (seed P) hcompact (W P) (connectedComponentIn B a) (hCmem a ha)
    by_contra hne
    exact disjoint_left.mp (hdis hproj.1 hTL hne)
      ⟨a, mem_connectedComponentIn (hbd a ha), ha⟩ hxT
  let f (a : {a : HubbardCut M P.val (seed P) // (W P).projection a = x}) :
      {C : {C : Set (HubbardCut M P.val (seed P)) //
        C ∈ GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))} //
          (W P).projection '' C.val = T} :=
    ⟨⟨connectedComponentIn B a.val, hCmem a.val a.property⟩, hCimage a.val a.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have hcomp : connectedComponentIn B a.val = connectedComponentIn B b.val :=
      congrArg (fun C => C.val.val) hab
    have hi := (M.geodesicComplementCut_cuff_projection_bijOn L hL hdis hgeo P.val P.property
      (seed P) hcompact (W P) (connectedComponentIn B a.val) (hCmem a.val a.property)).2
    exact Subtype.ext (hi (mem_connectedComponentIn (hbd a.val a.property))
      (hcomp.symm ▸ mem_connectedComponentIn (hbd b.val b.property)) (a.property.trans b.property.symm))
  · intro C
    have hxi : x ∈ (W P).projection '' C.val.val := C.property.symm ▸ hxT
    obtain ⟨a, haC, hax⟩ := hxi
    refine ⟨⟨a, hax⟩, Subtype.ext (Subtype.ext ?_)⟩
    obtain ⟨z, _hz, hzC⟩ := C.val.property
    exact (connectedComponentIn_eq (hzC.symm ▸ haC)).symm.trans hzC

/-- Every original cuff occurs exactly twice among all actual intrinsic
cuffs of all actual completed pieces. No pants recognition is needed. -/
theorem geodesicCompletedCuffCopies_card_eq_two
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))
    (T : Set X) (hTL : T ∈ L) : Nat.card (geodesicCompletedCuffCopies M L seed W T) = 2 := by
  obtain ⟨q, _hq, htrace⟩ := hgeo T hTL
  let x := q.curve 0
  have hxT : x ∈ T := htrace ▸ mem_range_self 0
  let E : geodesicCompletedCutFiber M L seed W x ≃ geodesicCompletedCuffCopies M L seed W T :=
    Equiv.sigmaCongrRight fun P =>
      geodesicCompletedPieceFiberCuffEquiv M L seed W hL hdis hgeo P (hcompact P) T hTL x hxT
  rw [← Nat.card_congr E]
  exact geodesicCompletedCutFiber_card_eq_two M L seed W hL hdis hgeo x (mem_sUnion.mpr ⟨T, hTL, hxT⟩)

/-- The complete intrinsic boundary census can be indexed by an original
cuff and its actual intrinsic copies. The component and cuff indices are
retained in the equivalence. -/
def geodesicCompletedCuffsByOriginalEquiv
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    geodesicCompletedCuffs M L seed ≃
      Σ T : L, geodesicCompletedCuffCopies M L seed W T.val := by
  let f (I : geodesicCompletedCuffs M L seed) : Set X := (W I.1).projection '' I.2.val
  have hf (I : geodesicCompletedCuffs M L seed) : f I ∈ L :=
    (M.geodesicComplementCut_cuff_projection_bijOn L hL hdis hgeo I.1.val I.1.property
      (seed I.1) (hcompact I.1) (W I.1) I.2.val I.2.property).1
  refine (Equiv.sigmaSubtypeFiberEquiv f (fun T => T ∈ L) hf).symm.trans
    (Equiv.sigmaCongrRight fun T => ?_)
  exact
    { toFun := fun I => ⟨I.val.1, I.val.2, I.property⟩
      invFun := fun I => ⟨⟨I.1, I.2.val⟩, I.2.property⟩
      left_inv := by rintro ⟨⟨P, C⟩, h⟩; rfl
      right_inv := by rintro ⟨P, ⟨C, h⟩⟩; rfl }

include W

/-- The total number of all actual intrinsic cuffs is twice the number of
original simple closed cut geodesics. This is valid before pants recognition. -/
theorem geodesicCompletedCuffs_card_eq_twice
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    Nat.card (geodesicCompletedCuffs M L seed) = 2 * L.ncard := by
  classical
  let : Fintype L := hL.fintype
  let (T : L) : Finite (geodesicCompletedCuffCopies M L seed W T.val) :=
    Nat.finite_of_card_ne_zero (by
      rw [geodesicCompletedCuffCopies_card_eq_two M L seed W hL hdis hgeo hcompact T.val T.property]
      decide)
  rw [Nat.card_congr (geodesicCompletedCuffsByOriginalEquiv M L seed W hL hdis hgeo hcompact),
    Nat.card_sigma]
  calc
    _ = ∑ _T : L, 2 := by
      apply Finset.sum_congr rfl
      intro T _hT
      exact geodesicCompletedCuffCopies_card_eq_two M L seed W hL hdis hgeo hcompact T.val T.property
    _ = 2 * L.ncard := by
      simp [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.mul_comm]

/-- The full intrinsic cuff family is finite, including when the original
cut family is empty. -/
theorem finite_geodesicCompletedCuffs
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    Finite (geodesicCompletedCuffs M L seed) := by
  let : Finite L := hL.to_subtype
  let (T : L) : Finite (geodesicCompletedCuffCopies M L seed W T.val) :=
    Nat.finite_of_card_ne_zero (by
      rw [geodesicCompletedCuffCopies_card_eq_two M L seed W hL hdis hgeo hcompact T.val T.property]
      decide)
  exact Finite.of_equiv (Σ T : L, geodesicCompletedCuffCopies M L seed W T.val)
    (geodesicCompletedCuffsByOriginalEquiv M L seed W hL hdis hgeo hcompact).symm

/-- The intrinsic cuff total is the sum over the entire actual component
family of the intrinsic boundary-component counts. -/
theorem geodesicCompletedCuffs_card_eq_sum
    [Fintype {P : Set X // P ∈ geodesicComplementComponents L}]
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    Nat.card (geodesicCompletedCuffs M L seed) =
      ∑ P : {P : Set X // P ∈ geodesicComplementComponents L},
        (GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))).ncard := by
  let : Finite (Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
      {C : Set (HubbardCut M P.val (seed P)) //
        C ∈ GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))}) :=
    finite_geodesicCompletedCuffs M L seed W hL hdis hgeo hcompact
  let (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      Finite {C : Set (HubbardCut M P.val (seed P)) //
        C ∈ GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))} :=
    Finite.of_injective (fun C => (⟨P, C⟩ : geodesicCompletedCuffs M L seed))
      (fun _a _b h => eq_of_heq (Sigma.mk.inj h).2)
  exact Nat.card_sigma

/-- The total intrinsic boundary count, expressed as a sum over all actual
pieces, equals twice the original cut count. -/
theorem geodesicCompletedCuff_sum_eq_twice
    [Fintype {P : Set X // P ∈ geodesicComplementComponents L}]
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val)) :
    (∑ P : {P : Set X // P ∈ geodesicComplementComponents L},
      (GraphMinor.Surface.cuffs (HubbardCut M P.val (seed P))).ncard) = 2 * L.ncard :=
  (geodesicCompletedCuffs_card_eq_sum M L seed W hL hdis hgeo hcompact).symm.trans
    (geodesicCompletedCuffs_card_eq_twice M L seed W hL hdis hgeo hcompact)

end LowDimensionalTopology.Geometry.Surfaces
