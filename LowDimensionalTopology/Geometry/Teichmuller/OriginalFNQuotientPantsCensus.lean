/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualPantsQuotientEuler
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNQuotientGeodesicFamily
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMaximalCutAssembly
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNoInteriorGeodesic
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

private def openSigmaHomeomorph {A : Type} {X : A → Type}
    [∀ a, TopologicalSpace (X a)] (U : ∀ a, Set (X a)) :
    (Σ a, U a) ≃ₜ {p : Σ a, closure (U a) | p.2.val ∈ U p.1} := by
  let f (a : A) : U a → closure (U a) := fun x => ⟨x.val, subset_closure x.property⟩
  have hf (a : A) : IsEmbedding (f a) :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : U a → X a))
  let F : (Σ a, U a) → Σ a, closure (U a) := fun p => ⟨p.1, f p.1 p.2⟩
  have hF : IsEmbedding F :=
    (Topology.isEmbedding_sigmaMap (f₁ := id) Function.injective_id).mpr hf
  have hr : range F = {p : Σ a, closure (U a) | p.2.val ∈ U p.1} := by
    ext p
    constructor
    · rintro ⟨⟨a, x⟩, rfl⟩
      exact x.property
    · intro hp
      exact ⟨⟨p.1, p.2.val, hp⟩, rfl⟩
  exact hF.toHomeomorph.trans (Homeomorph.setCongr hr)

private theorem connectedComponent_sigma_piece
    {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    (Core : A → Type) [∀ a, TopologicalSpace (Core a)] [∀ a, ConnectedSpace (Core a)]
    (a : A) (u : Core a) :
    connectedComponent (⟨a, u⟩ : Σ b, Core b) = range (Sigma.mk a) := by
  apply subset_antisymm
  · rintro ⟨b, v⟩ hv
    have hf : Continuous (Sigma.fst : (Σ b, Core b) → A) :=
      continuous_sigma fun _ => continuous_const
    have hb : b ∈ Sigma.fst '' connectedComponent (⟨a, u⟩ : Σ b, Core b) := ⟨⟨b, v⟩, hv, rfl⟩
    rw [hf.image_connectedComponent_eq_singleton] at hb
    have hba : b = a := hb
    subst b
    exact mem_range_self v
  · exact (isPreconnected_range continuous_sigmaMk).subset_connectedComponent ⟨u, rfl⟩

private theorem complement_homeomorph_component
    {A X : Type} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace X]
    (Core : A → Type) [∀ a, TopologicalSpace (Core a)] [∀ a, ConnectedSpace (Core a)]
    (K : Set X) (E : (Σ a, Core a) ≃ₜ ↥(Kᶜ)) (a : A) (u : Core a) :
    connectedComponentIn Kᶜ (E ⟨a, u⟩).val = range (fun v => (E ⟨a, v⟩).val) := by
  have he : E '' connectedComponent (⟨a, u⟩ : Σ b, Core b) = connectedComponent (E ⟨a, u⟩) := by
    simpa only [connectedComponentIn_univ, Set.image_univ, E.surjective.range_eq] using
      E.image_connectedComponentIn (s := univ) (x := ⟨a, u⟩) (mem_univ _)
  rw [connectedComponentIn, dite_eq_left (E ⟨a, u⟩).property]
  change Subtype.val '' connectedComponent (E ⟨a, u⟩) = _
  rw [← he, connectedComponent_sigma_piece Core a u, image_image, ← range_comp]
  rfl

section Actual
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hd : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)

local notation "Q" => Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)
local notation "F" => originalGeodesicPantsQuotientCuff inc R M U q ht hs hd H

/-- The SAME actual original open core maps into the literal finite quotient. -/
def originalGeodesicPantsQuotientOpenPiece (a : Fin (2 * g - 2)) : C(U a, Q) :=
  ⟨fun u => Quotient.mk _ ⟨a, ⟨u.val, subset_closure u.property⟩⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))⟩

/-- The complete actual complement of all glued cuffs is the disjoint
union of the SAME original open pants. The map retains each original point. -/
theorem exists_originalGeodesicPantsQuotient_complement_homeomorph
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hcensus : ∀ a, range (fun i => range (q a i).curve) =
      {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T}) :
    ∃ E : (Σ a, U a) ≃ₜ ↥(⋃ j, range (F j))ᶜ,
      ∀ p, (E p).val = originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H p.1 p.2 := by
  classical
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let β := fun a i => originalPantsCuffParameter (U a) (q a i) (ht a i)
  let hβ := fun a i => originalPantsCuffParameter_injective (U a) (q a i) (ht a i) (hs a i)
  let H₁ := originalPantsCoreBoundaryMap inc R M U q ht H
  let f := finitePants_pairEmbedding inc (fun a => closure (U a)) β hβ H₁
  let hf := finitePants_pairEmbedding_injective inc (fun a => closure (U a)) β hβ
    (originalPantsCuffParameter_disjoint R M U q ht hd) H₁
  let Bd := range (fun p : (Fin (3 * g - 3) × Fin 2) × AddCircle (1 : ℝ) => f p.1 p.2)
  let π := Quotient.mk (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)
  let K := π '' Bd
  have hfront (a : Fin (2 * g - 2)) : frontier (U a) = ⋃ i, range (q a i).curve := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hcensus a).ge ⟨x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨i, (Set.ext_iff.mp hi x).mpr (mem_connectedComponentIn hx)⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨z, _hz, he⟩ := (hcensus a).le (mem_range_self i)
      exact connectedComponentIn_subset _ _ (he.symm ▸ mem_range_self t)
  have hBd : Bd = {p : Σ a, closure (U a) | p.2.val ∈ frontier (U p.1)} := by
    rw [show Bd = range (fun p : (Fin (3 * g - 3) × Fin 2) × AddCircle (1 : ℝ) =>
      finitePants_pairEmbedding inc (fun a => closure (U a)) β hβ H₁ p.1 p.2) from rfl,
      finitePants_pairEmbedding_range]
    ext p
    simp only [mem_sigma_iff, mem_univ, true_and, mem_iUnion]
    change (∃ i, p.2 ∈ range (β p.1 i)) ↔ p.2.val ∈ frontier (U p.1)
    rw [hfront]
    constructor
    · rintro ⟨i, t, ht'⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [← ht']
      exact original_cuff_period_mem_trace (q p.1 i) t
    · intro hp
      obtain ⟨i, t, ht'⟩ := mem_iUnion.mp hp
      exact ⟨i, (t : AddCircle (1 : ℝ)), Subtype.ext ht'⟩
  have hcompl : Bdᶜ = {p : Σ a, closure (U a) | p.2.val ∈ U p.1} := by
    ext p
    rw [hBd]
    change p.2.val ∉ frontier (U p.1) ↔ p.2.val ∈ U p.1
    rw [(hP p.1).1.frontier_eq]
    simp only [mem_sdiff, p.2.property, true_and, not_not]
  have hK : K = ⋃ j, range (F j) := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨⟨j, c⟩, t⟩, rfl⟩, rfl⟩
      let z : range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve :=
        ⟨(q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).periodic.lift t,
          original_cuff_period_mem_trace _ t⟩
      have hz : finitePairedCuffMap f hf j t = F j z := rfl
      have hc : c = 0 ∨ c = 1 := by omega
      rcases hc with rfl | rfl
      · exact mem_iUnion.mpr ⟨j, z, rfl⟩
      · change π (f (j, 1) t) ∈ ⋃ j, range (F j)
        have he : π (f (j, 1) t) = finitePairedCuffMap f hf j t :=
          finitePairedCuffMap_second f hf j t
        rw [he, hz]
        exact mem_iUnion.mpr ⟨j, z, rfl⟩
    · intro hx
      obtain ⟨j, z, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨t, ht'⟩ := z.property
      refine ⟨f (j, 0) (t : AddCircle (1 : ℝ)), ⟨((j, 0), (t : AddCircle (1 : ℝ))), rfl⟩, ?_⟩
      apply congrArg π
      apply congrArg (Sigma.mk (inc.copy (j, 0)).1)
      exact Subtype.ext ht'
  let E₀ : ↥(Bdᶜ) ≃ₜ ↥(Kᶜ) :=
    (finiteBoundaryPairing_interior_isOpenEmbedding f hf finitePants_otherSide
      finitePants_otherSide_involutive).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (finiteBoundaryPairing_interior_range f hf finitePants_otherSide
        finitePants_otherSide_involutive))
  let E₁ : (Σ a, U a) ≃ₜ ↥(Bdᶜ) :=
    (openSigmaHomeomorph U).trans (Homeomorph.setCongr hcompl.symm)
  let E := E₁.trans (E₀.trans (Homeomorph.setCongr (congrArg Set.compl hK)))
  refine ⟨E, fun p => ?_⟩
  rfl
/-- Each original open pants piece embeds openly in the SAME quotient,
including when two of its own boundary labels are paired. -/
theorem originalGeodesicPantsQuotientOpenPiece_isOpenEmbedding
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hcensus : ∀ a, range (fun i => range (q a i).curve) =
      {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T})
    (a : Fin (2 * g - 2)) :
    IsOpenEmbedding (originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a) := by
  obtain ⟨E, hE⟩ := exists_originalGeodesicPantsQuotient_complement_homeomorph
    inc R M U q ht hs hd H hP hcensus
  let : T2Space Q :=
    (originalGeodesicPantsGluing_compact_t2 inc R M U q ht hs hd H (fun a => (hP a).2.1)).2
  let (j : Fin (3 * g - 3)) : CompactSpace
      (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve) :=
    isCompact_iff_compactSpace.mp (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).isCompact_trace
  have hK : IsClosed (⋃ j, range (F j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_range (F j).continuous).isClosed
  have hEopen : IsOpenEmbedding (fun p => (E p).val) :=
    hK.isOpen_compl.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
  have heq : (fun p => (E p).val) =
      (fun p => originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H p.1 p.2) := funext hE
  rw [heq] at hEopen
  exact hEopen.comp IsOpenEmbedding.sigmaMk

/-- Every actual complement component is exactly one original open-core
image, and every original piece occurs. This is the full census. -/
theorem originalGeodesicPantsQuotient_component_census
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hcensus : ∀ a, range (fun i => range (q a i).curve) =
      {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T})
    (L : Set (Set Q)) (hL : ⋃₀ L = ⋃ j, range (F j)) :
    geodesicComplementComponents L =
      range (fun a => range (originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a)) := by
  classical
  obtain ⟨E, hE⟩ := exists_originalGeodesicPantsQuotient_complement_homeomorph
    inc R M U q ht hs hd H hP hcensus
  let (a : Fin (2 * g - 2)) : ConnectedSpace (U a) :=
    Subtype.connectedSpace (hP a).isPathConnected.isConnected
  have hcomp (a : Fin (2 * g - 2)) (u : U a) :
      connectedComponentIn (⋃ j, range (F j))ᶜ
        (originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a u) =
        range (originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a) := by
    simpa only [hE] using complement_homeomorph_component (fun a => U a) _ E a u
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hL] at hx ⊢
    obtain ⟨⟨a, u⟩, he⟩ := E.surjective ⟨x, hx⟩
    have he' := congrArg Subtype.val he
    rw [hE] at he'
    exact ⟨a, (hcomp a u).symm.trans (congrArg (connectedComponentIn (⋃ j, range (F j))ᶜ) he')⟩
  · rintro ⟨a, rfl⟩
    let u : U a := Classical.choice inferInstance
    refine ⟨originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a u, ?_, ?_⟩
    · rw [hL]
      simpa only [hE] using (E ⟨a, u⟩).property
    · rw [hL]
      exact hcomp a u

/-- A same-trace actual simple geodesic family gives the entire target
pants decomposition and its SAME original piece enumeration. No target
FN record or decomposing-system premise is supplied. -/
theorem exists_originalGeodesicPantsQuotient_decomposition
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hcensus : ∀ a, range (fun i => range (q a i).curve) =
      {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T})
    (S : ClosedRiemannSurface Q) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (c : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hcs : ∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → Q))
    (hcr : ∀ j, range (c j).curve = range (F j)) :
    ∃ e : Fin (2 * g - 2) ≃
      {P : Set Q // P ∈ geodesicComplementComponents (range (fun j => range (c j).curve))},
      (∀ a, (e a).val = range (originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a)) ∧
      (∀ P ∈ geodesicComplementComponents (range (fun j => range (c j).curve)),
        IsHyperbolicPairOfPants N P) ∧
      IsGeodesicDecomposingSystem N (range (fun j => range (c j).curve)) := by
  classical
  let := S.compactSpace
  let L := range (fun j => range (c j).curve)
  have hL : ⋃₀ L = ⋃ j, range (F j) := by simp only [L, sUnion_range, hcr]
  have hpieces := originalGeodesicPantsQuotient_component_census inc R M U q ht hs hd H hP hcensus L hL
  let P := fun a => originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a
  let idx : Fin (2 * g - 2) → {C : Set Q // C ∈ geodesicComplementComponents L} :=
    fun a => ⟨range (P a), hpieces.symm ▸ mem_range_self a⟩
  obtain ⟨E, hE⟩ := exists_originalGeodesicPantsQuotient_complement_homeomorph
    inc R M U q ht hs hd H hP hcensus
  have hi : Function.Injective idx := by
    intro a b hab
    have hr : range (P a) = range (P b) := congrArg Subtype.val hab
    obtain ⟨u, hu⟩ := (hP a).isPathConnected.nonempty
    let u₀ : U a := ⟨u, hu⟩
    have hu' : P a u₀ ∈ range (P b) := hr ▸ mem_range_self u₀
    obtain ⟨v, hv⟩ := hu'
    have he : E ⟨a, u₀⟩ = E ⟨b, v⟩ := by
      apply Subtype.ext
      rw [hE, hE]
      exact hv.symm
    exact congrArg Sigma.fst (E.injective he)
  have hj : Function.Surjective idx := by
    rintro ⟨C, hC⟩
    obtain ⟨a, ha⟩ := hpieces.le hC
    exact ⟨a, Subtype.ext ha⟩
  let e := Equiv.ofBijective idx ⟨hi, hj⟩
  have hfamily : IsSimpleGeodesicFamily N L := by
    constructor
    · rintro C ⟨j, rfl⟩
      exact ⟨c j, hcs j, rfl⟩
    · rintro C ⟨j, rfl⟩ D ⟨k, rfl⟩ hne
      change Disjoint (range (c j).curve) (range (c k).curve)
      rw [hcr j, hcr k]
      exact originalGeodesicPantsQuotientCuff_pairwise_disjoint inc R M U q ht hs hd H
        (fun hjk => hne (congrArg (fun i => range (c i).curve) hjk))
  have htarget : ∀ C ∈ geodesicComplementComponents L, IsHyperbolicPairOfPants N C := by
    intro C hC
    obtain ⟨a, rfl⟩ := hpieces.le hC
    have hEmb := originalGeodesicPantsQuotientOpenPiece_isOpenEmbedding inc R M U q ht hs hd H hP hcensus a
    let EC : range (P a) ≃ₜ pantsPlanarRegion := hEmb.isEmbedding.toHomeomorph.symm.trans (hP a).2.2.1.some
    refine ⟨hEmb.isOpen_range, isClosed_closure.isCompact, ⟨EC⟩, ?_⟩
    exact N.geodesicComplement_geodesicFrontier L (finite_range _) hfamily.2 hfamily.1 _ hC
  have hmax : IsGeodesicDecomposingSystem N L :=
    hfamily.isGeodesicDecomposingSystem_of_no_simple_interior
      (fun C hC r hr => IsHyperbolicPairOfPants.not_simple_closed_geodesic_subset N C (htarget C hC) r hr)
  exact ⟨e, fun _ => rfl, htarget, hmax⟩

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
