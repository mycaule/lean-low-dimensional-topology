/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalEmbeddedGeodesicNormalization

/-! Compactness of actual chosen-lift cut completions, retaining each local
side and the original ambient topology. The bounded-piece argument extends
the existing pants kernel argument to arbitrary original open connected pieces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- A bounded connected native piece over the actual open region has
relatively compact image in the same chosen-lift kernel. The needed deck
move is constructed from one genuine point of the piece. -/
theorem openLiftKernel_bounded_piece_compact
    (hP : IsOpen P) (hconn : IsPathConnected P) (S : Set ℍ) (hS : IsPreconnected S)
    (hSP : ∀ w ∈ S, M.halfPlaneCover w ∈ P)
    (u : ℍ) (r : ℝ) (hSb : S ⊆ Metric.closedBall u r) :
    ∃ K : Set (PantsNielsenExtension M P z), IsCompact K ∧
      ∀ w (hw : w ∈ S), (openLiftKernelHomeomorph M P z hP hconn
        ⟨M.halfPlaneCover w, hSP w hw⟩).val ∈ K := by
  by_cases hne : S.Nonempty
  · obtain ⟨v, hv⟩ := hne
    let E := openLiftKernelHomeomorph M P z hP hconn
    let N := pantsNielsenExtensionModel M P z
    let F : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
    have hpK := (E ⟨M.halfPlaneCover v, hSP v hv⟩).property
    obtain ⟨a, ha, haE⟩ := (pantsNielsenExtensionModel_component_image M P z).symm.subset hpK
    have hma : M.discCover a = M.halfPlaneCover v := by
      calc
        M.discCover a = pantsNielsenExtensionProjection M P z (N.discCover a) := rfl
        _ = pantsNielsenExtensionProjection M P z (E ⟨M.halfPlaneCover v, hSP v hv⟩).val :=
          congrArg (pantsNielsenExtensionProjection M P z) haE
        _ = M.halfPlaneCover v := openLiftKernelHomeomorph_original_projection M P z hP hconn _
    have hma' : M.halfPlaneCover (F.symm a) = M.discCover a := by
      change M.discCover (F (F.symm a)) = M.discCover a
      rw [F.apply_symm_apply]
    let := R.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
    obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v (F.symm a)).mp (hma.symm.trans hma'.symm)
    have hdeck := (hΓ g).mp hg
    let G := (hSLIsometry g).toHomeomorph
    let H : ℍ → extendedUnitDisc := F ∘ G
    have hH : Continuous H := F.continuous.comp G.continuous
    have hproject (w : ℍ) : M.discCover (H w) = M.halfPlaneCover w := hdeck w
    have hva : H v = a := by
      change F (g • v) = a
      rw [hgv, F.apply_symm_apply]
    have himage : H '' S ⊆ M.discCover ⁻¹' P := by
      rintro _ ⟨w, hw, rfl⟩
      change M.discCover (H w) ∈ P
      rw [hproject]
      exact hSP w hw
    have hHC : H '' S ⊆ connectedComponentIn (M.discCover ⁻¹' P) z.val := by
      have h := (hS.image H hH.continuousOn).subset_connectedComponentIn ⟨v, hv, hva⟩ himage
      rwa [← connectedComponentIn_eq ha] at h
    let K := N.halfPlaneCover '' (G '' Metric.closedBall u r)
    refine ⟨K, ((isCompact_closedBall u r).image G.continuous).image
      N.halfPlaneCover_covering.continuous, ?_⟩
    intro w hw
    have hwC := hHC (mem_image_of_mem H hw)
    have hsq := openLiftKernelHomeomorph_projection M P z hP hconn ⟨H w, hwC⟩
    have harg : (⟨M.discCover (H w), connectedComponentIn_subset (M.discCover ⁻¹' P) z.val hwC⟩ : P) =
        ⟨M.halfPlaneCover w, hSP w hw⟩ := Subtype.ext (hproject w)
    rw [harg] at hsq
    rw [hsq]
    exact ⟨G w, ⟨w, hSb hw, rfl⟩, rfl⟩
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro w hw
    exact (hne ⟨w, hw⟩).elim


/-- Retain exactly the connected local sides belonging to the actual component.
Different local sides may belong to that same global component. -/
theorem finite_local_sides_restrict_component
    {Y : Type*} [TopologicalSpace Y] (K : Set Y) (y : Y)
    (W : Set Y) (F : Finset (Set Y)) (hF : ∀ A ∈ F, IsPreconnected A)
    (hcover : (⋃ A ∈ F, A) = W \ K) :
    ∃ G : Finset (Set Y),
      (∀ A ∈ G, IsPreconnected A ∧ A ⊆ connectedComponentIn Kᶜ y) ∧
      (⋃ A ∈ G, A) = W ∩ connectedComponentIn Kᶜ y := by
  classical
  let G := F.filter (fun A => A ⊆ connectedComponentIn Kᶜ y)
  have hAW (A : Set Y) (hA : A ∈ F) : A ⊆ W \ K := by
    intro z hz
    exact hcover ▸ mem_iUnion₂.mpr ⟨A, hA, hz⟩
  refine ⟨G, ?_, ?_⟩
  · intro A hA
    exact ⟨hF A (Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨A, hAG, hzA⟩ := mem_iUnion₂.mp hz
      have hAF := (Finset.mem_filter.mp hAG).1
      exact ⟨(hAW A hAF hzA).1, (Finset.mem_filter.mp hAG).2 hzA⟩
    · rintro ⟨hzW, hzP⟩
      have hzK : z ∉ K := connectedComponentIn_subset Kᶜ y hzP
      obtain ⟨A, hAF, hzA⟩ := mem_iUnion₂.mp
        (hcover.symm ▸ (show z ∈ W \ K from ⟨hzW, hzK⟩))
      have hAP : A ⊆ connectedComponentIn Kᶜ y := by
        rw [connectedComponentIn_eq hzP]
        exact (hF A hAF).subset_connectedComponentIn hzA (fun a ha => (hAW A hAF ha).2)
      exact mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hAP⟩, hzA⟩

/-- Every closure point of an actual finite-cut component has finitely many
connected local sides of that component inside a prescribed neighborhood. -/
theorem HyperbolicSurfaceModel.geodesicComplement_local_sides_subset
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hP : P ∈ geodesicComplementComponents L)
    (x : X) (hx : x ∈ closure P) (O : Set X) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧
      ∃ F : Finset (Set X), (∀ A ∈ F, IsPreconnected A ∧ A ⊆ P) ∧
        (⋃ A ∈ F, A) = W ∩ P := by
  classical
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  obtain ⟨y, _hy, hPy⟩ := hP
  by_cases hxK : x ∈ ⋃₀ L
  · obtain ⟨W, hW, hxW, hWO, F, hF, hcover⟩ :=
      M.geodesicCut_local_sides_subset L hL hdis hgeo x hxK O hO hxO
    obtain ⟨G, hG, hGU⟩ := finite_local_sides_restrict_component (⋃₀ L) y W F hF hcover
    exact ⟨W, hW, hxW, hWO, G, by simpa only [hPy] using hG,
      by simpa only [hPy] using hGU⟩
  · have hK : IsClosed (⋃₀ L) := (hL.isCompact_sUnion (by
      intro C hC
      obtain ⟨q, _hq, rfl⟩ := hgeo C hC
      exact q.isCompact_trace)).isClosed
    let W := connectedComponentIn (O ∩ (⋃₀ L)ᶜ) x
    have hW : IsOpen W := (hO.inter hK.isOpen_compl).connectedComponentIn
    have hxW : x ∈ W := mem_connectedComponentIn ⟨hxO, hxK⟩
    have hWO : W ⊆ O := fun a ha => (connectedComponentIn_subset _ _ ha).1
    have hWK : W ⊆ (⋃₀ L)ᶜ := fun a ha => (connectedComponentIn_subset _ _ ha).2
    obtain ⟨a, haW, haP⟩ := mem_closure_iff.mp hx W hW hxW
    have hWP : W ⊆ P := by
      rw [← hPy, connectedComponentIn_eq (hPy.symm ▸ haP)]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haW hWK
    refine ⟨W, hW, hxW, hWO, {W}, ?_, ?_⟩
    · intro A hA
      have hAW : A = W := Finset.mem_singleton.mp hA
      subst A
      exact ⟨isPreconnected_connectedComponentIn, hWP⟩
    · simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left] using (inter_eq_left.mpr hWP).symm

/-- A finite collection of actual local sides fits into finitely many compact
native balls after genuine deck moves into the same chosen lift. -/
theorem HyperbolicSurfaceModel.geodesicComplement_locally_compact_kernel_image
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hP : P ∈ geodesicComplementComponents L)
    (hopen : IsOpen P) (hconn : IsPathConnected P) (x : X) (hx : x ∈ closure P) :
    ∃ (W : Set X) (K : Set (PantsNielsenExtension M P z)),
      IsOpen W ∧ x ∈ W ∧ IsCompact K ∧
      ∀ p : P, p.val ∈ W → (openLiftKernelHomeomorph M P z hopen hconn p).val ∈ K := by
  classical
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x
  obtain ⟨E, huE, hpE⟩ := M.halfPlaneCover_covering.isLocalHomeomorph u
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (E.open_source.mem_nhds huE)
  let O := E '' Metric.ball u r
  have hO : IsOpen O := E.isOpen_image_of_subset_source Metric.isOpen_ball hball
  have hxO : x ∈ O := ⟨u, Metric.mem_ball_self hr, (congrFun hpE u).symm.trans hu⟩
  have hOE : O ⊆ E.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact E.map_source (hball hv)
  obtain ⟨W, hW, hxW, hWO, F, hF, hcover⟩ :=
    M.geodesicComplement_local_sides_subset P L hL hdis hgeo hP x hx O hO hxO
  have hAW (A : F) : (A : Set X) ⊆ W := by
    intro a ha
    exact ((hcover ▸ mem_iUnion₂.mpr ⟨A.val, A.property, ha⟩) : a ∈ W ∩ P).1
  let S (A : F) : Set ℍ := E.symm '' (A : Set X)
  have hS (A : F) : IsPreconnected (S A) := (hF A.val A.property).1.image E.symm
    (E.symm.continuousOn.mono ((hAW A).trans (hWO.trans hOE)))
  have hproj (A : F) (a : X) (ha : a ∈ (A : Set X)) :
      M.halfPlaneCover (E.symm a) = a := by
    rw [hpE]
    exact E.right_inv (hOE (hWO (hAW A ha)))
  have hSP (A : F) (v : ℍ) (hv : v ∈ S A) : M.halfPlaneCover v ∈ P := by
    obtain ⟨a, ha, rfl⟩ := hv
    rw [hproj A a ha]
    exact (hF A.val A.property).2 ha
  have hSb (A : F) : S A ⊆ Metric.closedBall u r := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨v, hv, hva⟩ := hWO (hAW A ha)
    rw [← hva, E.left_inv (hball hv)]
    exact Metric.ball_subset_closedBall hv
  choose K hK hcontain using fun A : F =>
    openLiftKernel_bounded_piece_compact M P z hopen hconn (S A) (hS A) (hSP A) u r (hSb A)
  refine ⟨W, ⋃ A : F, K A, hW, hxW, isCompact_iUnion hK, ?_⟩
  intro p hpW
  obtain ⟨A, hAF, hpA⟩ := mem_iUnion₂.mp
    (hcover.symm ▸ (show p.val ∈ W ∩ P from ⟨hpW, p.property⟩))
  let a : F := ⟨A, hAF⟩
  have hpS : E.symm p.val ∈ S a := ⟨p.val, hpA, rfl⟩
  have hp' : (⟨M.halfPlaneCover (E.symm p.val), hSP a _ hpS⟩ : P) = p :=
    Subtype.ext (hproj a p.val hpA)
  exact mem_iUnion.mpr ⟨a, hp' ▸ hcontain a (E.symm p.val) hpS⟩

/-- Compact original component closure implies compact closure of the same
chosen-lift kernel. All local cut sides remain represented. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_closure_isCompact
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hP : P ∈ geodesicComplementComponents L) (hcompact : IsCompact (closure P)) :
    IsCompact (closure (pantsNielsenKernel M P z)) := by
  classical
  let := (pantsNielsenExtensionRiemannSurface M P z).t2Space
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  choose O K hO hxO hK hcontain using fun x : closure P =>
    M.geodesicComplement_locally_compact_kernel_image P z L hL hdis hgeo hP hopen hconn x.val x.property
  have hcover : closure P ⊆ ⋃ x : closure P, O x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover O hO hcover
  let K' := ⋃ x ∈ t, K x
  have hK' : IsCompact K' := t.isCompact_biUnion (fun x _ => hK x)
  have hsub : pantsNielsenKernel M P z ⊆ K' := by
    intro y hy
    obtain ⟨p, hp⟩ := (openLiftKernelHomeomorph M P z hopen hconn).surjective ⟨y, hy⟩
    obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.mp (ht (subset_closure p.property))
    have hm := hcontain x p hpx
    rw [hp] at hm
    exact mem_iUnion₂.mpr ⟨x, hxt, hm⟩
  exact hK'.of_isClosed_subset isClosed_closure (closure_minimal hsub hK'.isClosed)

/-- The literal Hubbard completion of an actual finite geodesic-cut component
is compact whenever that original component has compact ambient closure. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_compactSpace
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hP : P ∈ geodesicComplementComponents L) (hcompact : IsCompact (closure P)) :
    CompactSpace (HubbardCut M P z) := by
  let : CompactSpace (closure (pantsNielsenKernel M P z)) := isCompact_iff_compactSpace.mp
    (M.geodesicComplement_kernel_closure_isCompact P z L hL hdis hgeo hP hcompact)
  exact (hubbardCutClosedKernelHomeomorph M P z).symm.compactSpace

/-- The original geodesic-multicurve predicate suffices for compactness of its
literal completed pieces; single traversals are produced internally. -/
theorem IsGeodesicMulticurve.hubbardCut_compactSpace
    {C : Set (EssentialSimpleCircle X)} (hC : IsGeodesicMulticurve M C)
    (hfin : C.Finite) (hP : P ∈ hubbardPieces C) (hcompact : IsCompact (closure P)) :
    CompactSpace (HubbardCut M P z) := by
  classical
  let := R.t2Space
  let L : Set (Set X) := (fun c : EssentialSimpleCircle X => range c.val) '' C
  have hL : L.Finite := hfin.image _
  have hLd : L.Pairwise Disjoint := by
    rintro Q ⟨c, hc, rfl⟩ V ⟨d, hd, rfl⟩ hne
    exact hC.1.1 hc hd (fun he => hne (congrArg (fun c : EssentialSimpleCircle X => range c.val) he))
  have hLg : ∀ Q ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = Q := by
    rintro Q ⟨c, hc, rfl⟩
    exact hC.single_traversal_witnesses c hc
  have hUnion : ⋃₀ L = hubbardCurveUnion C := by
    ext x
    simp [L, hubbardCurveUnion]
  have hK : IsClosed (hubbardCurveUnion C) :=
    (hfin.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
  have heq : hubbardPieces C = geodesicComplementComponents L := by
    unfold hubbardPieces geodesicComplementComponents
    simp only [sUnion_singleton, hUnion, hK.closure_eq]
  exact M.geodesicComplementCut_compactSpace P z L hL hLd hLg (heq ▸ hP) hcompact

end LowDimensionalTopology.Geometry.Surfaces
