/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ClosedDecomposingSystemCardinalities
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHubbardIntrinsicCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexLengthMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticModelTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsReconstruction

/-! The genuine original metric completion of each component of a closed
maximal geodesic cut is the closed core of its own exact stabilizer, with
the full original intrinsic distance and the entire original interior.
No pants decomposition or metric-completion certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology UniformSpace
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

/-- The closures of all actual finite-cut components cover the same
original surface, including both sides of every cut circle. -/
theorem HyperbolicSurfaceModel.geodesicComplement_iUnion_closure
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C) :
    (⋃ P : {P : Set X // P ∈ geodesicComplementComponents L}, closure P.val) = univ := by
  classical
  have hs (P : {P : Set X // P ∈ geodesicComplementComponents L}) :
      Nonempty (M.discCover ⁻¹' P.val) := by
    obtain ⟨x, hx⟩ := (isConnected_of_mem_geodesicComplementComponents L P.property).nonempty
    obtain ⟨u, hu⟩ := M.discCover_surjective x
    refine ⟨⟨u, ?_⟩⟩
    change M.discCover u ∈ P.val
    rw [hu]
    exact hx
  let seed (P : {P : Set X // P ∈ geodesicComplementComponents L}) := Classical.choice (hs P)
  have hg : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, ht⟩ := hgeo C hC
    exact ⟨q, ht⟩
  let W (P : {P : Set X // P ∈ geodesicComplementComponents L}) :=
    M.geodesicComplementCutCompletion L hL hg P.val P.property (seed P)
  ext x
  constructor
  · exact fun _ => mem_univ x
  · intro _hx
    obtain ⟨⟨P, a⟩, ha⟩ := geodesicCompletedCutProjection_surjective M L seed W hL hdis hgeo x
    apply mem_iUnion.mpr
    refine ⟨P, ?_⟩
    rw [← hubbardCut_projection_range_eq_closure M P.val (seed P)
      (M.geodesicComplement_open_pathConnected L hL hg P.val P.property).2
      (by rw [M.geodesicComplement_closedLift_image L hL hdis hgeo P.val P.property (seed P)]
          exact isClosed_closure) (W P)]
    exact ⟨a, ha⟩

/-- Every actual component of a maximal cut has its genuine cuspfree
three-cuff signature on its own unchanged exact-stabilizer quotient. -/
theorem IsGeodesicDecomposingSystem.exists_three_cuff_signature
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ∃ (hNE : DiscreteGroups.IsNonElementary (pantsNielsenStabilizer M P s))
      (hFG : (pantsNielsenStabilizer M P s).FG),
      HasNielsenFuchsianSignature (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s))
        hNE hFG 0 [] 0 3 ∧
      pantsNielsenKernel M P s =
        threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE := by
  have hfinite := original_simpleGeodesicFamily_finite R hg hgenus hL.1
  obtain ⟨hNE, hFG, k, t, hSig, hcore⟩ := M.geodesicComplement_exists_nielsenSignature
    hg hgenus L hfinite hL.pairwise_disjoint (fun _ hC => hL.exists_geodesic hC) P hP s
  have hper := hL.nielsenCore_simple_circles_peripheral R hfinite P hP s hNE hcore
  have hk : k = 0 := hSig.genus_eq_zero_of_peripheral_simple_circles hper
  subst k
  have htLow := hSig.boundary_ge_three_of_genus_zero
  have htHigh := hSig.boundary_count_le_three_of_peripheral_simple_circles hper
  have ht : t = 3 := by omega
  subst t
  exact ⟨hNE, hFG, hSig, hcore⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the same original point metric, construct the literal uniform
intrinsic completion and its actual three-ended closed-core model. Both
the original inclusion and projection are retained; their distances are
the full original path-length infimum, not an auxiliary model distance. -/
theorem IsGeodesicDecomposingSystem.exists_original_completed_pants_piece
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ∃ (m : OriginalGeneralizedPantsModel) (V : OriginalIntrinsicCutCompletion G P)
      (e : V.Completed ≃ₜ m.Core),
      m.group = pantsNielsenStabilizer M P s ∧ m.cusps = 0 ∧ m.cuffs = 3 ∧
      (letI := V.completedMetric
       ∀ a b : V.Completed, edist a b = m.lengthInf (e a) (e b)) ∧
      e '' range V.inclusion = m.openCore ∧
      ∃ (W : HubbardCutCompletion M P s) (E : V.Completed ≃ₜ HubbardCut M P s),
        (∀ x, V.project x = W.projection (E x)) ∧
        ∀ a : P, E (V.inclusion a) = W.inclusion a := by
  let := R.compactSpace
  have hfinite := original_simpleGeodesicFamily_finite R hg hgenus hL.1
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hL.exists_geodesic hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hfinite hgeo P hP
  obtain ⟨hNE, hFG, hSig, hcore⟩ := hL.exists_three_cuff_signature R hg hgenus P hP s
  let N := pantsNielsenExtensionModel M P s
  let D := originalHyperbolicDiscGroup N
  let m : OriginalGeneralizedPantsModel :=
    { group := pantsNielsenStabilizer M P s
      disc := D
      non_elementary := hNE
      finitely_generated := hFG
      no_elliptic := N.no_elliptic
      cusps := 0
      cuffs := 3
      total_ends := rfl
      signature := hSig }
  have hc := M.geodesicComplement_kernel_preimage_hConvex L hgeo P hP s
  have hclosed : IsClosed (M.discCover '' hubbardClosedLift M P s) := by
    rw [M.geodesicComplement_closedLift_image L hfinite hL.pairwise_disjoint
      (fun _ hC => hL.exists_geodesic hC) P hP s]
    exact isClosed_closure
  let W := M.geodesicComplementCutCompletion L hfinite hgeo P hP s
  let V := originalHubbardIntrinsicCompletion M P s G hmetric hopen hconn hc hclosed W
  have hcl : closure (pantsNielsenKernel M P s) = threeBoundaryClosedCore D hNE := by
    rw [← pantsNielsenExtensionModel_image_closure_component M P s,
      M.geodesicComplement_closedLift_eq_closedCore L hfinite P hP s hL.pairwise_disjoint
        (fun _ hC => hL.exists_geodesic hC) isClosed_closure.isCompact hNE]
    rfl
  let := W.cutMetric
  let := W.openMetric
  let E := W.uniformCompletionIsometry
  let F := hubbardCutClosedKernelHomeomorph M P s
  let e : V.Completed ≃ₜ m.Core := E.toHomeomorph.trans (F.trans (Homeomorph.setCongr hcl))
  have he (a : P) : (e (V.inclusion a)).val =
      (openLiftKernelHomeomorph M P s hopen hconn a).val := by
    change (F (E (a : Completion P))).val = _
    rw [W.uniformCompletionIsometry_coe]
    change (F (F.symm _)).val = _
    rw [F.apply_symm_apply]
    rfl
  refine ⟨m, V, e, rfl, rfl, rfl, ?_, ?_, W, E.toHomeomorph, ?_, ?_⟩
  · let Nm := threeBoundaryQuotientModel m.disc m.no_elliptic
    have hc' : HConvex (Nm.halfPlaneCover ⁻¹' threeBoundaryClosedCore D hNE) := by
      change HConvex (N.halfPlaneCover ⁻¹' threeBoundaryClosedCore D hNE)
      rw [← hcl, N.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        N.halfPlaneCover_covering.continuous]
      exact hc.closure
    intro a b
    change edist a b = hubbardPieceLengthInf Nm (threeBoundaryClosedCore D hNE) (e a) (e b)
    rw [Nm.hubbardPieceLengthInf_eq_distance_of_hConvex_preimage _ hc']
    calc
      edist a b = edist (E a) (E b) := (E.isometry.edist_eq a b).symm
      _ = ENNReal.ofReal (Nm.distance (e a).val (e b).val) := by
        rw [edist_dist]
        have hd : Nm.distance (e a).val (e b).val = N.distance (e a).val (e b).val := by
          exact N.distance_eq_of_injective_cover_square Nm id Function.injective_id
            (fun _ => rfl) (e a).val (e b).val
        rw [hd]
        rfl
  · ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      change (e (V.inclusion a)).val ∈ threeBoundaryOpenCore D hNE
      rw [he, ← hcore]
      exact (openLiftKernelHomeomorph M P s hopen hconn a).property
    · intro hx
      have hxK : x.val ∈ pantsNielsenKernel M P s := hcore.symm ▸ hx
      let a := (openLiftKernelHomeomorph M P s hopen hconn).symm ⟨x.val, hxK⟩
      refine ⟨V.inclusion a, mem_range_self a, ?_⟩
      apply Subtype.ext
      rw [he]
      exact congrArg Subtype.val ((openLiftKernelHomeomorph M P s hopen hconn).apply_symm_apply _)
  · exact fun _ => rfl
  · exact W.uniformCompletionIsometry_coe

end LowDimensionalTopology.Geometry.Surfaces
