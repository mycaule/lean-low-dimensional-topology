/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFiniteQuotientEuler
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPrescribedFiniteQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnnularPantsBoundaryGerms
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedRegionTopologicalBoundary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsPantsEuler

/-! Euler characteristic and native handle genus of the actual finite
annular pants quotient. All closed-core collars are produced from their
actual regular geodesic boundary germs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane ContinuousMap
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

section WholeBoundary
variable {A : Type} (Core : A → Type) [∀ a, TopologicalSpace (Core a)]
    [∀ a, CompactSpace (Core a)] [∀ a, T2Space (Core a)]
    [∀ a, ChartedSpace (EuclideanHalfSpace 2) (Core a)]

private def sigmaBoundaryInclusion : C((Σ a, GraphMinor.Surface.bd (Core a)), Σ a, Core a) where
  toFun p := ⟨p.1, p.2.val⟩
  continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk.comp continuous_subtype_val

private def pieceBoundaryCollar (a : A) :
    {c : GraphMinor.Surface.bd (Core a) × Ico (0 : ℝ) 1 → Core a //
      TauCeti.IsCollar Subtype.val c} := by
  let h := TauCeti.isCollared_iff.mp
    (halfSpaceChartedSpace_boundary_isCollared (Y := Core a))
  exact ⟨h.choose, h.choose_spec⟩

private def sigmaBoundaryCollar
    (p : (Σ a, GraphMinor.Surface.bd (Core a)) × Ico (0 : ℝ) 1) : Σ a, Core a :=
  ⟨p.1.1, (pieceBoundaryCollar Core p.1.1).val (p.1.2, p.2)⟩

private theorem sigmaBoundaryCollar_isCollar :
    TauCeti.IsCollar (sigmaBoundaryInclusion Core) (sigmaBoundaryCollar Core) := by
  constructor
  · have hs : IsOpenEmbedding (fun p : Σ a : A, GraphMinor.Surface.bd (Core a) × Ico (0 : ℝ) 1 =>
        (⟨p.1, (pieceBoundaryCollar Core p.1).val p.2⟩ : Σ a, Core a)) := by
      exact (Topology.isOpenEmbedding_sigmaMap (f₁ := id)
        (f₂ := fun a => (pieceBoundaryCollar Core a).val) Function.injective_id).mpr
          fun a => (pieceBoundaryCollar Core a).property.isOpenEmbedding
    exact hs.comp Homeomorph.sigmaProdDistrib.isOpenEmbedding
  · intro p
    exact congrArg (Sigma.mk p.1) ((pieceBoundaryCollar Core p.1).property.apply_zero p.2)

/-- The exact intrinsic boundary of a finite disjoint actual core system
has a whole genuine collar, in the unchanged disjoint-union topology. -/
theorem exists_sigma_boundary_collar (Bd : Set (Σ a, Core a))
    (hBd : Bd = univ.sigma (fun a => GraphMinor.Surface.bd (Core a))) :
    ∃ c : Bd × Ico (0 : ℝ) 1 → Σ a, Core a, TauCeti.IsCollar Subtype.val c := by
  let E : Bd ≃ₜ (Σ a, GraphMinor.Surface.bd (Core a)) :=
    (Homeomorph.setCongr hBd).trans (sigmaSubsetHomeomorph _).symm
  let C := sigmaBoundaryCollar Core
  let c := C ∘ (E.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1)))
  refine ⟨c, ?_, ?_⟩
  · exact (sigmaBoundaryCollar_isCollar Core).isOpenEmbedding.comp
      (E.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  · intro p
    have h := (sigmaBoundaryCollar_isCollar Core).apply_zero (E p)
    change C (E p, ⟨0, by norm_num⟩) = p.val
    exact h.trans (congrArg Subtype.val
      ((sigmaSubsetHomeomorph (fun a => GraphMinor.Surface.bd (Core a))).apply_symm_apply
        ((Homeomorph.setCongr hBd) p)))
end WholeBoundary

section FinitePants
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    (Core : Fin (2 * g - 2) → Type) [∀ a, TopologicalSpace (Core a)] [∀ a, T2Space (Core a)]
    (β : ∀ a, Fin 3 → C(B, Core a)) (hβ : ∀ a i, Function.Injective (β a i))
    (H : ∀ j : Fin (3 * g - 3),
      range (β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) ≃ₜ
        range (β (inc.copy (j, 1)).1 (inc.copy (j, 1)).2))

/-- The original incidence and full cuff clocks enumerate the entire
boundary family, with both occurrences retained before gluing. -/
theorem finitePants_pairEmbedding_range :
    range (fun p : (Fin (3 * g - 3) × Fin 2) × B =>
      finitePants_pairEmbedding inc Core β hβ H p.1 p.2) =
        univ.sigma (fun a => ⋃ i, range (β a i)) := by
  classical
  let phase (s : Fin (3 * g - 3) × Fin 2) :=
    if s.2 = 0 then Homeomorph.refl B else finitePants_pairParameter inc Core β hβ H s.1
  ext p
  constructor
  · rintro ⟨⟨s, t⟩, rfl⟩
    exact ⟨mem_univ _, mem_iUnion.mpr ⟨(inc.copy s).2, mem_range_self _⟩⟩
  · rintro ⟨_, hp⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.mp hp
    let s := inc.copy.symm (p.1, i)
    refine ⟨(s, (phase s).symm t), ?_⟩
    have hs : inc.copy s = (p.1, i) := inc.copy.apply_symm_apply _
    change (⟨(inc.copy s).1, β (inc.copy s).1 (inc.copy s).2
      ((phase s) ((phase s).symm t))⟩ : Σ a, Core a) = p
    rw [(phase s).apply_symm_apply, hs]
    exact congrArg (Sigma.mk p.1) ht
end FinitePants

/-- Native regularity detects the whole intrinsic boundary of the same
literal closed core, without an assumed manifold-boundary certificate. -/
theorem original_closedRegion_boundary_of_native_regular
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X) (hU : IsOpen U)
    (hreg : interior (closure (M.halfPlaneCover ⁻¹' U)) = M.halfPlaneCover ⁻¹' U) :
    GraphMinor.Surface.bd (closure U) = {x | x.val ∈ frontier U} := by
  let := R.toRiemannAtlas.toChartedSpace
  have hreg' : interior (closure U) = U := by
    apply M.halfPlaneCover_surjective.preimage_injective
    rw [M.halfPlaneCover_covering.isOpenMap.preimage_interior_eq_interior_preimage
      M.halfPlaneCover_covering.continuous,
      M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        M.halfPlaneCover_covering.continuous]
    exact hreg
  ext x
  change ¬GraphMinor.Surface.IsInteriorPoint x ↔ x.val ∈ frontier U
  rw [complexChartedSpace_isInteriorPoint_subtype_iff, hreg', hU.frontier_eq]
  simp only [mem_sdiff, x.property, true_and]

private theorem actualPants_finiteCWType
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X) (hU : IsHyperbolicPairOfPants M U) :
    TauCeti.FiniteCWType U := by
  obtain ⟨L, hL, hdis, hgeo, _hunion, hcomp⟩ := hU.frontier_geodesic_cut
  exact M.geodesicComplement_finiteCWType L hL hdis hgeo U hcomp hU.2.1

private def sigmaOpenCoreHomeomorph {A : Type} {X : A → Type}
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

/-- The literal finite quotient of actual regular native pants has Euler
characteristic minus its actual number of pants. The whole boundary collar,
interior CW type and each minus-one contribution are all produced here. -/
theorem originalGeodesicPantsGluing_eulerChar_of_native_germs
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {X : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (X a)]
    (R : ∀ a, RiemannSurface (X a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (X a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → X a))
    (hd : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (hcensus : ∀ a, range (fun i => range (q a i).curve) =
      {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T})
    (hreg : ∀ a, interior (closure ((M a).halfPlaneCover ⁻¹' U a)) = (M a).halfPlaneCover ⁻¹' U a)
    (hloc : ∀ a u, u ∈ frontier ((M a).halfPlaneCover ⁻¹' U a) → ∃ L : HalfPlaneLine,
      ∀ᶠ v in 𝓝 u, v ∈ frontier ((M a).halfPlaneCover ⁻¹' U a) ↔ v ∈ L.carrier)
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
    [TauCeti.FiniteCWType (Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H))] :
    TauCeti.eulerChar (Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)) =
      -((2 * g - 2 : ℕ) : ℤ) := by
  classical
  let (a : Fin (2 * g - 2)) : T2Space (X a) := (R a).t2Space
  let (a : Fin (2 * g - 2)) : CompactSpace (closure (U a)) :=
    isCompact_iff_compactSpace.mp (hP a).2.1
  let (a : Fin (2 * g - 2)) : ConnectedSpace (closure (U a)) :=
    Subtype.connectedSpace (hP a).isPathConnected.isConnected.closure
  let (a : Fin (2 * g - 2)) : ChartedSpace (EuclideanHalfSpace 2) (closure (U a)) :=
    (M a).closedRegionChartedSpace (U a) (hP a).1 (hreg a) (hloc a)
  let β := fun a i => originalPantsCuffParameter (U a) (q a i) (ht a i)
  let hβ := fun a i => originalPantsCuffParameter_injective (U a) (q a i) (ht a i) (hs a i)
  let H₁ := originalPantsCoreBoundaryMap inc R M U q ht H
  let f := finitePants_pairEmbedding inc (fun a => closure (U a)) β hβ H₁
  let hf := finitePants_pairEmbedding_injective inc (fun a => closure (U a)) β hβ
    (originalPantsCuffParameter_disjoint R M U q ht hd) H₁
  let Bd := range (fun p : (Fin (3 * g - 3) × Fin 2) × AddCircle (1 : ℝ) => f p.1 p.2)
  have hfront (a : Fin (2 * g - 2)) : frontier (U a) = ⋃ i, range (q a i).curve := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hcensus a).ge ⟨x, hx, rfl⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      exact (Set.ext_iff.mp hi x).mpr (mem_connectedComponentIn hx)
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨t, rfl⟩ := hi
      obtain ⟨z, _hz, he⟩ := (hcensus a).le (mem_range_self i)
      exact connectedComponentIn_subset _ _ (he.symm ▸ mem_range_self t)
  have hbdy (a : Fin (2 * g - 2)) :
      GraphMinor.Surface.bd (closure (U a)) = {x | x.val ∈ frontier (U a)} :=
    original_closedRegion_boundary_of_native_regular (M a) (U a) (hP a).1 (hreg a)
  have hBd : Bd = univ.sigma (fun a => GraphMinor.Surface.bd (closure (U a))) := by
    rw [show Bd = range (fun p : (Fin (3 * g - 3) × Fin 2) × AddCircle (1 : ℝ) =>
      finitePants_pairEmbedding inc (fun a => closure (U a)) β hβ H₁ p.1 p.2) from rfl,
      finitePants_pairEmbedding_range]
    ext p
    simp only [mem_sigma_iff, mem_univ, true_and]
    rw [hbdy]
    rw [mem_iUnion]
    change (∃ i, p.2 ∈ range (β p.1 i)) ↔ p.2.val ∈ frontier (U p.1)
    rw [hfront]
    constructor
    · rintro ⟨i, t, ht'⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [← ht']
      exact original_cuff_period_mem_trace (q p.1 i) t
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      obtain ⟨t, ht'⟩ := hi
      exact ⟨i, (t : AddCircle (1 : ℝ)), Subtype.ext ht'⟩
  obtain ⟨c, hc⟩ := exists_sigma_boundary_collar (fun a => closure (U a)) Bd hBd
  have hcompl : Bdᶜ = {p : Σ a, closure (U a) | p.2.val ∈ U p.1} := by
    ext p
    rw [hBd]
    change ¬(p.1 ∈ univ ∧ p.2 ∈ GraphMinor.Surface.bd (closure (U p.1))) ↔ p.2.val ∈ U p.1
    rw [hbdy]
    change ¬(True ∧ p.2.val ∈ frontier (U p.1)) ↔ p.2.val ∈ U p.1
    rw [(hP p.1).1.frontier_eq]
    simp only [mem_sdiff, p.2.property, true_and, not_not]
  let E : ↥(Bdᶜ) ≃ₜ (Σ a, U a) :=
    (Homeomorph.setCongr hcompl).trans (sigmaOpenCoreHomeomorph U).symm
  let (a : Fin (2 * g - 2)) : TauCeti.FiniteCWType (U a) := actualPants_finiteCWType (M a) (U a) (hP a)
  let := finiteCWType_sigma (fun a => U a)
  let hCWU := E.finiteCWType
  let := hCWU
  let EB : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let : TauCeti.FiniteCWType (AddCircle (1 : ℝ)) := EB.finiteCWType
  have hχB : TauCeti.eulerChar (AddCircle (1 : ℝ)) = 0 :=
    EB.eulerChar_eq.trans (circle_eulerChar inferInstance)
  let : TauCeti.FiniteCWType (Quotient (finiteBoundaryPairingSetoid f hf
      finitePants_otherSide finitePants_otherSide_involutive)) := by
    change TauCeti.FiniteCWType (Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H))
    infer_instance
  have hχ := finitePairedQuotient_eulerChar_eq_complement_of_collar f hf hχB c hc inferInstance hCWU
  have hpiece (a : Fin (2 * g - 2)) : TauCeti.eulerChar (U a) = -1 := by
    let e : U a ≃ₜ pantsPlanarRegion := (hP a).2.2.1.some
    let : TauCeti.FiniteCWType pantsPlanarRegion := e.symm.finiteCWType
    exact e.eulerChar_eq.trans (pantsPlanarRegion_eulerChar inferInstance)
  exact hχ.trans (E.eulerChar_eq.trans (by
    rw [eulerChar_sigma]
    simp only [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_neg, mul_one]))

/-- For the actual prescribed annular models, native regularity, all
boundary germs and all compact pants facts are produced from the original
mirror inequalities. The resulting Euler formula concerns the SAME literal
finite quotient and its supplied original cuff maps. -/
theorem originalAnnularPantsGluing_eulerChar
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    (E r x : Fin (2 * g - 2) → ℝ)
    (hE : ∀ a, 1 < E a) (hr : ∀ a, 0 < r a)
    (hin : ∀ a, 1 + r a < x a) (hout : ∀ a, x a + r a < E a) :
    let N := fun a => originalFiniteAnnularPantsModel (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
    let U := fun a => originalFiniteAnnularPantsCore (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
    ∀ (q : ∀ a, Fin 3 → OriginalClosedGeodesic (N a))
      (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
      (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → _))
      (hd : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
      (_hcensus : ∀ a, range (fun i => range (q a i).curve) =
        {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T})
      (H : ∀ j : Fin (3 * g - 3),
        range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
          range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
      (hCW : TauCeti.FiniteCWType
        (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q ht hs hd H))),
      @TauCeti.eulerChar (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q ht hs hd H)) _ hCW =
        -((2 * g - 2 : ℕ) : ℤ) := by
  dsimp only
  intro q ht hs hd hcensus H hCW
  let := hCW
  exact originalGeodesicPantsGluing_eulerChar_of_native_germs inc _ _ _ q
    (fun a => (annularPair_originalCore_isPants_and_compact
      (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)).1)
    ht hs hd hcensus
    (fun a => (annularPair_actual_halfPlane_boundary_germs
      (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)).2.1)
    (fun a => (annularPair_actual_halfPlane_boundary_germs
      (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)).2.2) H

end LowDimensionalTopology.Geometry.Teichmuller
