/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedPantsCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCircleImage
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompleteBoundarylessModel
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence

/-! A finite actual original geodesic multicurve and every genuine metric
completed pants piece, on the unchanged original complete point metric.
The multicurve and all the piece models are constructed from the closed
genus assumption. No reference realization or pants decomposition is input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller
open LowDimensionalTopology.Geometry.Teichmuller

/-- A genuine original closed model supplies an actual finite multicurve
whose literal Hubbard pieces all have their full original metric completion
and their own three-cuff generalized-pants core. This constructs the metric
and whole-interior fields of the original finite completed-pants contract. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_closed_finite_pants_metric_data_of_model
    {X : Type} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y) :
    ∃ C : Set (EssentialSimpleCircle X),
      C.Finite ∧ IsMulticurve C ∧
      (∀ c ∈ C, range c.val ⊆ (U : Set X)) ∧
      (∀ c ∈ C, OriginalGeodesicCircleImage G c.val) ∧
      (hubbardPieces C).Finite ∧
      ∃ (V : (j : HubbardPieceIndex C) → OriginalIntrinsicCutCompletion G j.val)
        (m : HubbardPieceIndex C → OriginalGeneralizedPantsModel)
        (e : (j : HubbardPieceIndex C) → (V j).Completed ≃ₜ (m j).Core),
        (∀ j, (m j).cusps = 0 ∧ (m j).cuffs = 3) ∧
        (∀ j, letI := (V j).completedMetric
          ∀ a b : (V j).Completed, edist a b = (m j).lengthInf (e j a) (e j b)) ∧
        (∀ j, e j '' ((V j).inclusion '' {x : j.val | x.val ∈ U}) = (m j).openCore) ∧
        (⋃ j : HubbardPieceIndex C, range (V j).project) = univ := by
  classical
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨inc, ⟨D⟩⟩ := exists_original_fn_realization R hg hgenus M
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
  have hfin : C.Finite := finite_range c
  have hsingle : ∀ a ∈ C, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = range a.val := by
    rintro a ⟨i, rfl⟩
    exact ⟨D.cuff i, D.simple i, (htrace i).symm⟩
  have hfinP := finite_hubbardPieces_of_single_traversal (M := M) C hfin hmc.1 hsingle
  have hUnion : hubbardCurveUnion C = ⋃₀ L := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ⟨i, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
      exact mem_sUnion.mpr ⟨_, mem_range_self i, htrace i ▸ hx⟩
    · rintro ⟨_, ⟨i, rfl⟩, hx⟩
      exact mem_iUnion₂.mpr ⟨c i, mem_range_self i, (htrace i).symm ▸ hx⟩
  have hclosed : IsClosed (hubbardCurveUnion C) :=
    (hfin.isCompact_biUnion fun a _ => isCompact_range a.val.continuous).isClosed
  have hpieces : hubbardPieces C = geodesicComplementComponents L := by
    change geodesicComplementComponents {closure (hubbardCurveUnion C)} = _
    rw [hclosed.closure_eq]
    unfold geodesicComplementComponents
    simp only [sUnion_singleton, hUnion]
  have hp (j : HubbardPieceIndex C) : j.val ∈ geodesicComplementComponents L := hpieces ▸ j.property
  have hseed (j : HubbardPieceIndex C) : Nonempty (M.discCover ⁻¹' j.val) := by
    obtain ⟨x, hx⟩ := (isConnected_of_mem_geodesicComplementComponents L (hp j)).nonempty
    obtain ⟨u, hu⟩ := M.discCover_surjective x
    refine ⟨⟨u, ?_⟩⟩
    change M.discCover u ∈ j.val
    rw [hu]
    exact hx
  let seed (j : HubbardPieceIndex C) := Classical.choice (hseed j)
  choose m V e _hgroup hcusps hcuffs hdist hinterior _W _E _hproject _hinclusion
    using fun j : HubbardPieceIndex C =>
    D.decomposing.exists_original_completed_pants_piece R hg hgenus G hmetric j.val (hp j) (seed j)
  refine ⟨C, hfin, hmc, ?_, ?_, hfinP, V, m, e, ?_, hdist, ?_, ?_⟩
  · intro a _ha x _hx
    exact originalInterior_full_of_empty_boundary U hB x
  · rintro a ⟨i, rfl⟩
    exact originalGeodesicCircleImage_of_simple_originalGeodesic M G hmetric
      (D.cuff i) (D.simple i) (c i).val (htrace i)
  · exact fun j => ⟨hcusps j, hcuffs j⟩
  · intro j
    have hU : {x : j.val | x.val ∈ U} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact originalInterior_full_of_empty_boundary U hB x.val
    rw [hU, image_univ]
    exact hinterior j
  · ext x
    constructor
    · exact fun _ => mem_univ x
    · intro _hx
      have hcover := M.geodesicComplement_iUnion_closure L (finite_range _)
        D.decomposing.pairwise_disjoint (fun _ hC => D.decomposing.exists_geodesic hC)
      have hx : x ∈ ⋃ P : {P : Set X // P ∈ geodesicComplementComponents L}, closure P.val :=
        hcover.symm ▸ mem_univ x
      obtain ⟨P, hxP⟩ := mem_iUnion.mp hx
      let j : HubbardPieceIndex C := ⟨P.val, hpieces.symm ▸ P.property⟩
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      change x ∈ range (V j).projection
      rw [(V j).projection_range]
      exact hxP

/-- For the same original compact boundaryless metric, no global model
or decomposition is required. The given topological genus is retained,
while the complete hyperbolic model is constructed from the original G. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_closed_finite_pants_metric_data
    {X : Type} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    ∃ C : Set (EssentialSimpleCircle X),
      C.Finite ∧ IsMulticurve C ∧
      (∀ c ∈ C, range c.val ⊆ (U : Set X)) ∧
      (∀ c ∈ C, OriginalGeodesicCircleImage G c.val) ∧
      (hubbardPieces C).Finite ∧
      ∃ (V : (j : HubbardPieceIndex C) → OriginalIntrinsicCutCompletion G j.val)
        (m : HubbardPieceIndex C → OriginalGeneralizedPantsModel)
        (e : (j : HubbardPieceIndex C) → (V j).Completed ≃ₜ (m j).Core),
        (∀ j, (m j).cusps = 0 ∧ (m j).cuffs = 3) ∧
        (∀ j, letI := (V j).completedMetric
          ∀ a b : (V j).Completed, edist a b = (m j).lengthInf (e j a) (e j b)) ∧
        (∀ j, e j '' ((V j).inclusion '' {x : j.val | x.val ∈ U}) = (m j).openCore) ∧
        (⋃ j : HubbardPieceIndex C, range (V j).project) = univ := by
  let := R.compactSpace
  obtain ⟨R', M, _hcomplete, _hforward, _hbackward, hmetric⟩ :=
    G.exists_boundaryless_hyperbolic_model hB
  let Rc := ClosedRiemannSurface.ofRiemannSurface R'
  exact G.exists_closed_finite_pants_metric_data_of_model hB Rc hg hgenus M
    (fun x y => (hmetric x y).symm)

end LowDimensionalTopology.Geometry.Surfaces
