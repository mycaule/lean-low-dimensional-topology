/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingLiftCompactness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingComplement
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutCompletion
public import Mathlib.Analysis.Convex.GaugeRescale

/-! Every complementary region of a finite geodesic filling has connected frontier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

/-- For a relatively compact open set, a continuous open map taking the
boundary outside the image of the interior maps onto the exact frontier. -/
theorem image_frontier_of_compact_closure {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [T2Space B] {V : Set A} (ho : IsOpen V) (hk : IsCompact (closure V))
    {f : A → B} (hf : Continuous f) (hop : IsOpenMap f)
    (h : ∀ a ∈ frontier V, f a ∉ f '' V) :
    f '' frontier V = frontier (f '' V) := by
  have he : closure (f '' V) = f '' closure V :=
    subset_antisymm (closure_minimal (image_mono subset_closure) (hk.image hf).isClosed)
      (image_closure_subset_closure_image hf)
  rw [(hop V ho).frontier_eq, he]
  apply subset_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, frontier_subset_closure ha, rfl⟩, h a ha⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, hn⟩
    rw [ho.frontier_eq]
    exact ⟨a, ⟨ha, fun h' => hn (mem_image_of_mem f h')⟩, rfl⟩

/-- A bounded open hyperbolically convex cell has connected boundary. -/
theorem preconnected_frontier_of_hConvex {V : Set ℍ} (ho : IsOpen V) (hne : V.Nonempty)
    (hk : IsCompact (closure V)) (hc : HConvex V) : IsPreconnected (frontier V) := by
  let j := kleinCoordinate ∘ halfPlaneToDisc
  have hj : IsOpenEmbedding j := isOpenEmbedding_kleinCoordinate.comp cayleyHomeomorph.isOpenEmbedding
  have hv : Convex ℝ (j '' V) := by
    rw [image_comp]
    exact (discHConvex_iff_klein_convex _).mp ((hConvex_iff_cayley_discHConvex V).mp hc)
  obtain ⟨f, _, _, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv
    ((hj.isOpenMap V ho).interior_eq.symm ▸ hne.image j)
    ((hk.image hj.continuous).isBounded.subset (image_mono subset_closure))
  rw [← hj.isInducing.isPreconnected_image,
    image_frontier_of_compact_closure ho hk hj.continuous hj.isOpenMap (fun x hx hx' =>
      (ho.frontier_eq ▸ hx : x ∈ closure V \ V).2 (hj.injective.mem_set_image.mp hx')),
    ← f.isEmbedding.isInducing.isPreconnected_image, hf]
  exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
  (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Finset (Set X))
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hno : ∀ c : EssentialSimpleCircle X, ¬ range c.val ⊆ (⋃₀ (L : Set (Set X)))ᶜ)

include hgeo hno

/-- The full frontier of an actual complementary piece is the continuous
image of the frontier of one relatively compact convex lifting cell. -/
theorem HyperbolicSurfaceModel.filling_piece_frontier_preconnected (P : Set X)
    (hP : P ∈ geodesicComplementComponents (L : Set (Set X))) :
    IsPreconnected (frontier P) := by
  let := R.t2Space
  let V := (⋃₀ (L : Set (Set X)))ᶜ
  have hgeo' : ∀ C ∈ (L : Set (Set X)), ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, h⟩ := hgeo C hC
    exact ⟨q, h⟩
  have ho : IsOpen V := (L.finite_toSet.isCompact_sUnion (fun C hC => by
    obtain ⟨q, rfl⟩ := hgeo' _ hC
    exact q.isCompact_trace)).isClosed.isOpen_compl
  obtain ⟨x, hx, he⟩ := hP
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x
  have hc := M.halfPlaneCover_covering.continuous
  let z : M.halfPlaneCover ⁻¹' V := ⟨u, show M.halfPlaneCover u ∈ V from hu.symm ▸ hx⟩
  let K := connectedComponentIn (M.halfPlaneCover ⁻¹' V) u
  have hk : IsCompact (closure K) := M.isCompact_closure_filling_lift_component R L hgeo hno z
  have hconv : HConvex K := M.halfPlane_geodesicCut_component_hConvex _ hgeo' z
  have hKo : IsOpen K := (ho.preimage hc).connectedComponentIn
  have hpre := preconnected_frontier_of_hConvex hKo ⟨u, mem_connectedComponentIn z.property⟩ hk hconv
  have hxu : M.halfPlaneCover u ∈ connectedComponentIn V x := hu.symm ▸ mem_connectedComponentIn hx
  have hK : M.halfPlaneCover '' K = P := by
    have hpath := (M.geodesicComplement_open_pathConnected _ L.finite_toSet hgeo' P
      ⟨x, hx, he⟩).2
    have huP : M.halfPlaneCover u ∈ P := he ▸ hxu
    have he' : connectedComponentIn (M.halfPlaneCover ⁻¹' P) u = K := by
      rw [← he]
      exact connectedComponentIn_preimage_connectedComponentIn _ hc V x u hxu
    rw [← he']
    exact M.halfPlaneCover_component_image _ hpath ⟨u, huP⟩
  have hfront : ∀ a ∈ frontier K, M.halfPlaneCover a ∉ M.halfPlaneCover '' K := by
    rintro a ha ⟨b, hb, hba⟩
    have hf := frontier_connectedComponentIn_open_subset (ho.preimage hc) u ha
    rw [(ho.preimage hc).frontier_eq] at hf
    exact hf.2 (show M.halfPlaneCover a ∈ V from hba ▸
      (show M.halfPlaneCover b ∈ V from connectedComponentIn_subset (M.halfPlaneCover ⁻¹' V) u hb))
  rw [← hK, ← image_frontier_of_compact_closure hKo hk hc M.halfPlaneCover_covering.isOpenMap hfront]
  exact hpre.image _ hc.continuousOn

end LowDimensionalTopology.Geometry.Surfaces
