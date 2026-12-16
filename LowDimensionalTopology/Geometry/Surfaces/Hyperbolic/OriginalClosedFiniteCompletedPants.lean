/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedCompletedCuffs
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedFinitePantsMetricData
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIndexedIncidence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompleteBoundarylessModel
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence

/-! The original finite completed-pants structure on the same compact
boundaryless metric. All intrinsic boundary circles and both sides of
every original cut are produced from the actual completed cut census. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller
open LowDimensionalTopology.Geometry.Teichmuller

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the complete original structure from the actual maximal
trace family and an actual circle parametrization of precisely that family.
All completed pieces, cuff maps and two-side incidence are conclusions. -/
theorem IsGeodesicDecomposingSystem.exists_originalFiniteCompletedPants_of_circle_family
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y)
    (C : Set (EssentialSimpleCircle X)) (hfin : C.Finite) (hmc : IsMulticurve C)
    (himage : (fun c : EssentialSimpleCircle X => range c.val) '' C = L) :
    ∃ D : OriginalFiniteCompletedPants G, D.curves = C := by
  classical
  let := R.compactSpace
  let := R.t2Space
  have hfinite := original_simpleGeodesicFamily_finite R hg hgenus hL.1
  have hgeo : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = T :=
    fun _ hT => hL.exists_geodesic hT
  have hsingle : ∀ c ∈ C, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = range c.val := by
    intro c hc
    exact hgeo _ (himage ▸ mem_image_of_mem _ hc)
  have hUnion : hubbardCurveUnion C = ⋃₀ L := by
    rw [← himage]
    ext x
    simp [hubbardCurveUnion]
  have hclosed : IsClosed (hubbardCurveUnion C) :=
    (hfin.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
  have hpieces : hubbardPieces C = geodesicComplementComponents L := by
    change geodesicComplementComponents {closure (hubbardCurveUnion C)} = _
    rw [hclosed.closure_eq]
    unfold geodesicComplementComponents
    simp only [sUnion_singleton, hUnion]
  let J := HubbardPieceIndex C
  let component : J ≃ {P : Set X // P ∈ geodesicComplementComponents L} :=
    Equiv.subtypeEquivRight (fun _ => by rw [hpieces])
  have hs (j : J) : Nonempty (M.discCover ⁻¹' j.val) := by
    obtain ⟨x, hx⟩ := (isConnected_of_mem_geodesicComplementComponents L (component j).property).nonempty
    obtain ⟨u, hu⟩ := M.discCover_surjective x
    refine ⟨⟨u, ?_⟩⟩
    change M.discCover u ∈ j.val
    rw [hu]
    exact hx
  let seed (j : J) := Classical.choice (hs j)
  choose m V e c hcusps hcuffs hdist hinterior hcinj hcdis hccover hproj hlabel
    W E b hproject hinclusion htrace using fun j : J =>
      hL.exists_original_completed_pants_piece_with_cuffs R hg hgenus G hmetric j.val
        (component j).property (seed j)
  let seedAll (P : {P : Set X // P ∈ geodesicComplementComponents L}) := seed (component.symm P)
  let WAll (P : {P : Set X // P ∈ geodesicComplementComponents L}) := W (component.symm P)
  let B : OriginalPantsCuffIndex m ≃ geodesicCompletedCuffs M L seedAll :=
    Equiv.sigmaCongr component b
  let T : C ≃ L := Equiv.ofBijective
    (fun a => ⟨range a.val.val, himage ▸ mem_image_of_mem _ a.property⟩) (by
      constructor
      · intro a d had
        apply Subtype.ext
        by_contra hne
        have heq : range a.val.val = range d.val.val := congrArg Subtype.val had
        have hx : a.val.val 1 ∈ range d.val.val := by rw [← heq]; exact mem_range_self 1
        exact disjoint_left.mp (hmc.1 a.property d.property hne) (mem_range_self 1) hx
      · intro Q
        have hQ : Q.val ∈ (fun c : EssentialSimpleCircle X => range c.val) '' C :=
          himage.symm ▸ Q.property
        obtain ⟨a, ha, hQa⟩ := hQ
        exact ⟨⟨a, ha⟩, Subtype.ext hQa⟩)
  have hcompact (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      IsCompact (closure P.val) := isClosed_closure.isCompact
  let I := geodesicCompletedCuffsByOriginalEquiv M L seedAll WAll hfinite hL.pairwise_disjoint hgeo hcompact
  let F : L × Fin 2 ≃ Σ Q : L, geodesicCompletedCuffCopies M L seedAll WAll Q.val :=
    (Equiv.sigmaEquivProd L (Fin 2)).symm.trans
      (Equiv.sigmaCongrRight fun Q =>
        (geodesicCompletedCuffCopiesEquivFinTwo M L seedAll WAll hfinite
          hL.pairwise_disjoint hgeo hcompact Q.val Q.property).symm)
  let S : C × Fin 2 ≃ OriginalPantsCuffIndex m :=
    (Equiv.prodCongr T (Equiv.refl (Fin 2))).trans (F.trans (I.symm.trans B.symm))
  have hS (a : C × Fin 2) : (I (B (S a))).1 = T a.1 := by
    change (I (B (B.symm (I.symm (F (T a.1, a.2)))))).1 = _
    rw [B.apply_symm_apply, I.apply_symm_apply]
    rfl
  have hprojImage (a : OriginalPantsCuffIndex m) :
      range ((V a.1).project.comp (c a.1 a.2)) =
        (WAll (B a).1).projection '' (B a).2.val := by
    change range ((V a.1).project.comp (c a.1 a.2)) = (W a.1).projection '' (b a.1 a.2).val
    rw [← htrace, image_image, ← range_comp]
    exact congrArg range (funext fun z => hproject a.1 (c a.1 a.2 z))
  have hsurj : range S.toEmbedding = univ := S.surjective.range_eq
  refine ⟨{
    curves := C
    finite_curves := hfin
    multicurve := hmc
    curves_interior := fun _ _ _ _ => originalInterior_full_of_empty_boundary U hB _
    curves_geodesic := ?_
    finite_pieces := finite_hubbardPieces_of_single_traversal (M := M) C hfin hmc.1 hsingle
    pieces := V
    models := m
    equivalence := e
    distance_eq := hdist
    interior_eq := ?_
    cuffs := c
    cuffs_injective := hcinj
    cuffs_disjoint := hcdis
    cuffs_cover := ?_
    projection_geodesic := hproj
    sides := S.toEmbedding
    sides_eq := ?_
    original_boundary_disjoint := ?_
    original_boundary_cover := ?_
    projection_cover := ?_ }, rfl⟩
  · intro a ha
    obtain ⟨q, hq, hqtrace⟩ := hsingle a ha
    exact originalGeodesicCircleImage_of_simple_originalGeodesic M G hmetric q hq a.val hqtrace.symm
  · intro j
    have hU : {x : j.val | x.val ∈ U} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact originalInterior_full_of_empty_boundary U hB x.val
    rw [hU, image_univ]
    exact hinterior j
  · intro j
    have hU : {x : j.val | x.val ∈ U} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact originalInterior_full_of_empty_boundary U hB x.val
    rw [hU, image_univ]
    exact hccover j
  · intro a k
    change range ((V (S (a, k)).1).project.comp (c (S (a, k)).1 (S (a, k)).2)) = range a.val.val
    rw [hprojImage]
    have hh := geodesicCompletedCuffsByOriginalEquiv_originalImage M L seedAll WAll
      hfinite hL.pairwise_disjoint hgeo hcompact (B (S (a, k)))
    exact hh.trans (congrArg Subtype.val (hS (a, k)))
  · rw [hsurj]
    simp
  · have : IsEmpty {a : OriginalPantsCuffIndex m // a ∉ range S.toEmbedding} :=
      ⟨fun a => a.property (S.surjective a.val)⟩
    rw [hB]
    simp
  · ext x
    constructor
    · exact fun _ => mem_univ x
    · intro _hx
      have hx : x ∈ ⋃ P : {P : Set X // P ∈ geodesicComplementComponents L}, closure P.val :=
        (M.geodesicComplement_iUnion_closure L hfinite hL.pairwise_disjoint hgeo).symm ▸ mem_univ x
      obtain ⟨P, hxP⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨component.symm P, ?_⟩
      change x ∈ range (V (component.symm P)).projection
      rw [(V (component.symm P)).projection_range]
      exact hxP

/-- The same completed decomposition, forgetting only its explicitly retained curve family. -/
theorem IsGeodesicDecomposingSystem.hasOriginalFiniteCompletedPants_of_circle_family
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y)
    (C : Set (EssentialSimpleCircle X)) (hfin : C.Finite) (hmc : IsMulticurve C)
    (himage : (fun c : EssentialSimpleCircle X => range c.val) '' C = L) :
    HasOriginalFiniteCompletedPants G := by
  obtain ⟨D, _⟩ := hL.exists_originalFiniteCompletedPants_of_circle_family R hg hgenus
    G hB hmetric C hfin hmc himage
  exact ⟨D⟩

/-- Every compact boundaryless original metric on a closed carrier of
genus at least two has the complete original finite pants structure. The
actual global model, cut, intrinsic completions and both cuff copies are
constructed; the original G, U and A are unchanged. -/
theorem OriginalCompleteGeodesicBoundaryMetric.hasOriginalFiniteCompletedPants_of_closed_genus
    {X : Type} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    HasOriginalFiniteCompletedPants G := by
  classical
  let := R.compactSpace
  obtain ⟨R', M, _hcomplete, _hforward, _hbackward, hmetric⟩ :=
    G.exists_boundaryless_hyperbolic_model hB
  let Rc := ClosedRiemannSurface.ofRiemannSurface R'
  obtain ⟨inc, ⟨D⟩⟩ := exists_original_fn_realization Rc hg hgenus M
  choose c htrace hfree using fun i => (D.cuff i).exists_essentialSimpleCircle (D.simple i)
  let C := range c
  let L := range (fun i => range (D.cuff i).curve)
  have hclass : Function.Injective (fun i => (c i).freeClass) := by
    intro i j hij
    exact D.distinct (trace_eq_of_circle_class_eq (D.cuff i) (D.cuff j) (D.simple j)
      (c i) (c j) (hfree i) (hfree j) hij)
  have hmc : IsMulticurve C := by
    constructor
    · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hab
      change Disjoint (range (c i).val) (range (c j).val)
      rw [htrace, htrace]
      exact D.decomposing.pairwise_disjoint (mem_range_self i) (mem_range_self j)
        (fun h => hab (congrArg c (D.distinct h)))
    · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hab
      exact congrArg c (hclass hab)
  have himage : (fun a : EssentialSimpleCircle X => range a.val) '' C = L := by
    ext T
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (htrace i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨c i, mem_range_self i, htrace i⟩
  exact D.decomposing.hasOriginalFiniteCompletedPants_of_circle_family Rc hg hgenus G hB
    (fun x y => (hmetric x y).symm) C (finite_range c) hmc himage

end LowDimensionalTopology.Geometry.Surfaces
