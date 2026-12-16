/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCollarDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCutEulerZero

/-!
# The unchanged original open overlap is the positive-depth full boundary collar

The original complement intersects the produced collar neighborhood in the
entire actual completed boundary times `(0,1)`. All original gluing disappears
on this positive-depth locus. In particular the original overlap has produced
finite CW type and Euler characteristic zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A quotient which glues only the zero slice is a homeomorphism on
its entire positive-depth collar. -/
def quotientPositiveCollarHomeomorph
    {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (π : C(A, X)) (f : B → A) (c : B × Ico (0 : ℝ) 1 → A)
    (hc : TauCeti.IsCollar f c) (K : Set X)
    (hπ : IsQuotientMap π) (hV : IsOpen (π '' range c))
    (hsat : π ⁻¹' (π '' range c) = range c)
    (hbd : range f = π ⁻¹' K) (hK : IsClosed K)
    (hinj : ∀ a b, π a ∉ K → π b = π a → a = b) :
    (B × Ioo (0 : ℝ) 1) ≃ₜ ↥(Kᶜ ∩ (π '' range c)) := by
  let F := quotientCollarProjection π f c hc
  let U : Set ↥(π '' range c) := {v | v.val ∉ K}
  have hU : IsOpen U := hK.isOpen_compl.preimage continuous_subtype_val
  have hF := quotientCollarProjection_isQuotientMap π f c hc hπ hV hsat
  have hFr : IsQuotientMap (U.restrictPreimage F) := hF.restrictPreimage_isOpen hU
  have hFri : Function.Injective (U.restrictPreimage F) := by
    intro p q hpq
    apply Subtype.ext
    have he : F p.val = F q.val := congrArg Subtype.val hpq
    rcases quotientCollarProjection_fiber π f c hc K hbd hinj he with h | ⟨hp, _hq⟩
    · exact h
    · exact (p.property ((quotientCollarProjection_mem_cut_iff π f c hc K hbd p.val).mpr hp)).elim
  let e₂ := (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hFr, hFri⟩).homeomorph (U.restrictPreimage F)
  let e₁ : (B × Ioo (0 : ℝ) 1) ≃ₜ ↥(F ⁻¹' U) :=
    { toFun := fun p => ⟨(p.1, ⟨p.2.val, le_of_lt p.2.property.1, p.2.property.2⟩), by
        intro hp
        exact (ne_of_gt p.2.property.1)
          ((quotientCollarProjection_mem_cut_iff π f c hc K hbd _).mp hp)⟩
      invFun := fun p => (p.val.1, ⟨p.val.2.val, by
        have hne : (p.val.2 : ℝ) ≠ 0 := by
          intro hz
          exact p.property ((quotientCollarProjection_mem_cut_iff π f c hc K hbd p.val).mpr hz)
        exact lt_of_le_of_ne p.val.2.property.1 hne.symm, p.val.2.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₃ : U ≃ₜ ↥(Kᶜ ∩ (π '' range c)) :=
    { toFun := fun p => ⟨p.val.val, p.property, p.val.property⟩
      invFun := fun p => ⟨⟨p.val, p.property.2⟩, p.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e₁.trans (e₂.trans e₃)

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

include hL hgeo in
/-- The whole finite actual geodesic cut is closed in the unchanged
original surface. -/
theorem isClosed_geodesicCut : IsClosed (⋃₀ L) := by
  let := R.t2Space
  exact hL.isClosed_sUnion fun T hT => by
    obtain ⟨q, _hq, htrace⟩ := hgeo T hT
    exact htrace ▸ q.isCompact_trace.isClosed

/-- The whole positive-depth actual boundary collar is precisely the
intersection of the unchanged original complement and neighborhood. -/
def geodesicCutPositiveCollarHomeomorph :
    (geodesicCompletedBoundary M L seed × Ioo (0 : ℝ) 1) ≃ₜ
      ↥((⋃₀ L)ᶜ ∩ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) :=
  quotientPositiveCollarHomeomorph (geodesicCompletedCutProjection M L seed W)
    (geodesicCompletedBoundaryInclusion M L seed)
    (geodesicCompletedBoundaryCollar M L seed hL hdis hgeo hcompact)
    (geodesicCompletedBoundaryCollar_isCollar M L seed hL hdis hgeo hcompact) (⋃₀ L)
    (geodesicCompletedCutProjection_isQuotientMap M L seed W hL hdis hgeo hcompact)
    (isOpen_geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact)
    (geodesicCompletedBoundaryCollar_saturated M L seed W hL hdis hgeo hcompact)
    (geodesicCompletedBoundaryInclusion_range M L seed W hL hdis hgeo)
    (isClosed_geodesicCut M L hL hgeo)
    (geodesicCompletedCutProjection_inj_off_cut M L seed W hL hdis hgeo)

/-- The unchanged original open overlap has the homotopy type of the
entire actual completed boundary. -/
def geodesicCutPositiveCollarHomotopyEquiv :
    ↥((⋃₀ L)ᶜ ∩ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) ≃ₕ
      geodesicCompletedBoundary M L seed := by
  let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  exact (geodesicCutPositiveCollarHomeomorph M L seed W hL hdis hgeo hcompact).symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl (geodesicCompletedBoundary M L seed)).prodCongr
      (ContractibleSpace.hequiv_unit (Ioo (0 : ℝ) 1)).some).trans
      (Homeomorph.prodUnique (geodesicCompletedBoundary M L seed) Unit).toHomotopyEquiv)

/-- The original open overlap has produced finite CW type. -/
theorem geodesicCutPositiveCollar_finiteCWType :
    TauCeti.FiniteCWType ↥((⋃₀ L)ᶜ ∩ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) := by
  let := geodesicCompletedBoundary_finiteCWType M L hL hdis hgeo seed W hcompact
  exact (geodesicCutPositiveCollarHomotopyEquiv M L seed W hL hdis hgeo hcompact).finiteCWType

/-- The unchanged original overlap contributes zero Euler characteristic. -/
theorem geodesicCutPositiveCollar_eulerChar :
    let _ := geodesicCutPositiveCollar_finiteCWType M L seed W hL hdis hgeo hcompact
    TauCeti.eulerChar ↥((⋃₀ L)ᶜ ∩ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) = 0 := by
  let := geodesicCompletedBoundary_finiteCWType M L hL hdis hgeo seed W hcompact
  let := geodesicCutPositiveCollar_finiteCWType M L seed W hL hdis hgeo hcompact
  change TauCeti.eulerChar ↥((⋃₀ L)ᶜ ∩ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact) = 0
  exact (geodesicCutPositiveCollarHomotopyEquiv M L seed W hL hdis hgeo hcompact).eulerChar_eq.trans
    (geodesicCompletedBoundary_eulerChar M L hL hdis hgeo seed W hcompact)

end LowDimensionalTopology.Geometry.Surfaces
