/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsQuotientInterior
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsPositiveCollar
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsFiniteSums
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris

/-! Genuine Euler additivity for the literal finite paired-cuff quotient.
Only its actual whole-boundary collar is used; boundary orientation plays
no role in this topological calculation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

private def sigmaConstantHomeomorph {I B : Type} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace B] : Sigma (fun _ : I => B) ≃ₜ I × B where
  toFun p := (p.1, p.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_const.prodMk continuous_id
  continuous_invFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (@Sigma.mk I (fun _ => B) i)
    exact continuous_sigmaMk

private theorem finiteProduct_has_zero_euler
    {I B : Type} [TopologicalSpace I] [DiscreteTopology I] [Fintype I]
    [TopologicalSpace B] [TauCeti.FiniteCWType B] (hB : TauCeti.eulerChar B = 0) :
    ∃ hCW : TauCeti.FiniteCWType (I × B), @TauCeti.eulerChar (I × B) _ hCW = 0 := by
  let := finiteCWType_sigma (fun _ : I => B)
  let E : (I × B) ≃ₜ Sigma (fun _ : I => B) := sigmaConstantHomeomorph.symm
  let hCW := E.finiteCWType
  refine ⟨hCW, ?_⟩
  rw [E.eulerChar_eq, eulerChar_sigma]
  simp only [hB, Finset.sum_const_zero]

section FiniteBoundary
variable {g : ℕ} {B Z : Type} [TopologicalSpace B] [CompactSpace B]
    [TopologicalSpace Z] [T2Space Z]
    (f : (Fin (3 * g - 3) × Fin 2) → C(B, Z))
    (hf : Function.Injective (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2))

omit [CompactSpace B] [T2Space Z] in
theorem finitePairedBoundary_continuous :
    Continuous (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2) :=
  continuous_prod_of_discrete_left.mpr fun i => (f i).continuous

/-- The whole actual unglued boundary, including both local copies, is
exactly the disjoint union of its original full cuff parameters. -/
def finitePairedBoundaryHomeomorph :
    ((Fin (3 * g - 3) × Fin 2) × B) ≃ₜ range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2) :=
  ((finitePairedBoundary_continuous f).isClosedEmbedding hf).isEmbedding.toHomeomorph

/-- The actual glued cuff set has one whole original circle per global
cuff; no self-gluing label or point is lost from this description. -/
def finitePairedCutHomeomorph
    [CompactSpace Z] :
    (Fin (3 * g - 3) × B) ≃ₜ
      (Quotient.mk (finiteBoundaryPairingSetoid f hf finitePants_otherSide
        finitePants_otherSide_involutive) '' range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2)) := by
  let S := finiteBoundaryPairingSetoid f hf finitePants_otherSide finitePants_otherSide_involutive
  let q := Quotient.mk S
  let K := q '' range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2)
  let : T2Space (Quotient S) := (finiteBoundaryPairing_compact_t2 f hf
    finitePants_otherSide finitePants_otherSide_involutive).2
  let F : C(Fin (3 * g - 3) × B, K) :=
    ⟨fun p => ⟨q (f (p.1, 0) p.2), ⟨f (p.1, 0) p.2, ⟨((p.1, 0), p.2), rfl⟩, rfl⟩⟩,
      (continuous_quot_mk.comp (continuous_prod_of_discrete_left.mpr
        (fun j => (f (j, 0)).continuous))).subtype_mk _⟩
  have hi : Function.Injective F := by
    intro p r he
    have hq : q (f (p.1, 0) p.2) = q (f (r.1, 0) r.2) := congrArg Subtype.val he
    rcases Quotient.eq.mp hq with h | ⟨i, t, hp, hr⟩
    · have hpr := @hf ((p.1, 0), p.2) ((r.1, 0), r.2) h
      exact Prod.ext (congrArg (fun x => x.1.1) hpr) (congrArg (fun x : (Fin (3 * g - 3) × Fin 2) × B => x.2) hpr)
    · have hp' := @hf ((p.1, 0), p.2) (i, t) hp
      have hr' := @hf ((r.1, 0), r.2) (finitePants_otherSide i, t) hr
      exact Prod.ext
        ((congrArg (fun x => x.1.1) hp').trans (congrArg (fun x => x.1.1) hr').symm)
        ((congrArg (fun x : (Fin (3 * g - 3) × Fin 2) × B => x.2) hp').trans
          (congrArg (fun x : (Fin (3 * g - 3) × Fin 2) × B => x.2) hr').symm)
  have hs : Function.Surjective F := by
    rintro ⟨_, z, ⟨⟨⟨j, c⟩, t⟩, rfl⟩, rfl⟩
    refine ⟨(j, t), Subtype.ext ?_⟩
    have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with rfl | rfl
    · rfl
    · apply Quotient.sound
      exact Or.inr ⟨(j, 0), t, rfl, by simp only [finitePants_otherSide, Equiv.swap_apply_left]⟩
  exact (Equiv.ofBijective F ⟨hi, hs⟩).toHomeomorphOfContinuousClosed
    F.continuous F.continuous.isClosedMap

omit [CompactSpace B] [T2Space Z] in
/-- The exact preimage of the glued cut is the entire actual boundary. -/
theorem finitePairedCut_preimage :
    (Quotient.mk (finiteBoundaryPairingSetoid f hf finitePants_otherSide
      finitePants_otherSide_involutive)) ⁻¹'
      (Quotient.mk (finiteBoundaryPairingSetoid f hf finitePants_otherSide
        finitePants_otherSide_involutive) '' range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2)) =
      range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2) := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, he⟩
    rcases Quotient.eq.mp he with h | ⟨i, t, _hp, hz⟩
    · exact ⟨p, h⟩
    · exact ⟨(finitePants_otherSide i, t), hz.symm⟩
  · intro hz
    exact mem_image_of_mem _ hz

/-- Gluing only actual paired boundary points leaves Euler characteristic
unchanged from the whole unglued interior. A genuine complete boundary
collar supplies the open-cover contractions; no Euler identity is assumed. -/
theorem finitePairedQuotient_eulerChar_eq_complement_of_collar
    [CompactSpace Z] [TauCeti.FiniteCWType B] (hB : TauCeti.eulerChar B = 0)
    (c : range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2) × Ico (0 : ℝ) 1 → Z)
    (hc : TauCeti.IsCollar Subtype.val c)
    (hCWQ : TauCeti.FiniteCWType (Quotient (finiteBoundaryPairingSetoid f hf
      finitePants_otherSide finitePants_otherSide_involutive)))
    (hCWU : TauCeti.FiniteCWType
      ↥(range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2))ᶜ) :
    @TauCeti.eulerChar (Quotient (finiteBoundaryPairingSetoid f hf
      finitePants_otherSide finitePants_otherSide_involutive)) _ hCWQ =
      @TauCeti.eulerChar
        ↥(range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2))ᶜ _ hCWU := by
  classical
  let S := finiteBoundaryPairingSetoid f hf finitePants_otherSide finitePants_otherSide_involutive
  let Bd := range (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2)
  let q : C(Z, Quotient S) := ⟨Quotient.mk S, continuous_quot_mk⟩
  let K := q '' Bd
  let V := q '' range c
  let : T2Space (Quotient S) := (finiteBoundaryPairing_compact_t2 f hf
    finitePants_otherSide finitePants_otherSide_involutive).2
  let := hCWQ
  let := hCWU
  have hbd : range (Subtype.val : Bd → Z) = q ⁻¹' K := by
    rw [Subtype.range_coe]
    exact (finitePairedCut_preimage f hf).symm
  have hinj (a b : Z) (ha : q a ∉ K) (hab : q b = q a) : a = b := by
    have ha' : a ∉ Bd := fun hb => ha (mem_image_of_mem q hb)
    exact finiteBoundaryPairing_injective_off_boundary f hf finitePants_otherSide
      finitePants_otherSide_involutive ha' hab.symm
  have hsat : q ⁻¹' V = range c := by
    apply subset_antisymm
    · rintro a ⟨b, hb, he⟩
      by_cases ha : q a ∈ K
      · exact hc.range_subset_range (hbd.symm ▸ ha)
      · exact (hinj a b ha he) ▸ hb
    · intro a ha
      exact mem_image_of_mem q ha
  have hV : IsOpen V := by
    apply (isQuotientMap_quot_mk (r := S.r)).isOpen_preimage.mp
    change IsOpen (q ⁻¹' V)
    rw [hsat]
    exact hc.isOpenEmbedding.isOpen_range
  have hK : IsClosed K :=
    ((isCompact_range (finitePairedBoundary_continuous f)).image q.continuous).isClosed
  have hcover : Kᶜ ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · right
      obtain ⟨a, ha, rfl⟩ := hx
      exact mem_image_of_mem q (hc.range_subset_range (by rw [Subtype.range_coe]; exact ha))
    · exact Or.inl hx
  let E₀ : ↥(Bdᶜ) ≃ₜ ↥(Kᶜ) :=
    (finiteBoundaryPairing_interior_isOpenEmbedding f hf finitePants_otherSide
      finitePants_otherSide_involutive).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (finiteBoundaryPairing_interior_range f hf finitePants_otherSide
        finitePants_otherSide_involutive))
  let : TauCeti.FiniteCWType ↥(Kᶜ) := E₀.symm.finiteCWType
  obtain ⟨hCWB, hχB⟩ := finiteProduct_has_zero_euler (I := Fin (3 * g - 3) × Fin 2) hB
  let := hCWB
  let EB := finitePairedBoundaryHomeomorph f hf
  let : TauCeti.FiniteCWType Bd := EB.symm.finiteCWType
  have hχBd : TauCeti.eulerChar Bd = 0 := EB.symm.eulerChar_eq.trans hχB
  obtain ⟨hCWK, hχK⟩ := finiteProduct_has_zero_euler (I := Fin (3 * g - 3)) hB
  let := hCWK
  let EK := finitePairedCutHomeomorph f hf
  let : TauCeti.FiniteCWType K := EK.symm.finiteCWType
  have hχcut : TauCeti.eulerChar K = 0 := EK.symm.eulerChar_eq.trans hχK
  let HK := quotientCollarHomotopyEquiv q Subtype.val c hc K isQuotientMap_quot_mk hV hsat hbd hinj
  let : TauCeti.FiniteCWType V := HK.symm.finiteCWType
  have hχV : TauCeti.eulerChar V = 0 := HK.symm.eulerChar_eq.trans hχcut
  let EP := quotientPositiveCollarHomeomorph q Subtype.val c hc K
    isQuotientMap_quot_mk hV hsat hbd hK hinj
  let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  let HP : (Bd × Ioo (0 : ℝ) 1) ≃ₕ Bd :=
    (((ContinuousMap.HomotopyEquiv.refl Bd).prodCongr
      (ContractibleSpace.hequiv_unit (Ioo (0 : ℝ) 1)).some).trans
      (Homeomorph.prodUnique Bd Unit).toHomotopyEquiv)
  let HI := EP.symm.toHomotopyEquiv.trans HP
  let : TauCeti.FiniteCWType ↥(Kᶜ ∩ V) := HI.finiteCWType
  have hχI : TauCeti.eulerChar ↥(Kᶜ ∩ V) = 0 := HI.eulerChar_eq.trans hχBd
  have he := TauCeti.eulerChar_add_eulerChar_inter_of_union_eq_univ hK.isOpen_compl hV hcover
  rw [hχI, hχV, add_zero, add_zero] at he
  exact he.trans E₀.symm.eulerChar_eq

end FiniteBoundary
end LowDimensionalTopology.Geometry.Teichmuller
