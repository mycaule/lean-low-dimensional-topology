module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryGeometry
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.ClosedLocalLines
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleRealEmbedding

/-!
# Essentiality of the actual original boundary circles

A supplied nullhomotopy lifts through the actual native covering. The lifted
circle has connected image in one proved complete-line frontier component.
A native isometric line coordinate would then embed Circle continuously in
R, contradicting its actual antipodal intermediate-value equality. Thus the
original finite retained census consists of essential simple circles; no
closed-geodesic or primitive-axis certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A genuine complete native geodesic line cannot contain a continuously
embedded circle. -/
theorem HalfPlaneLine.not_injective_circle_map (L : HalfPlaneLine) (f : C(Circle, ℍ))
    (hmem : ∀ z : Circle, f z ∈ L.carrier) : ¬ Function.Injective f := by
  intro hinj
  obtain ⟨γ, hγ, hrange⟩ := L.exists_isometric_param
  let e : ℝ ≃ₜ L.carrier := hγ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let c : C(Circle, L.carrier) := ⟨fun z => ⟨f z, hmem z⟩, f.continuous.subtype_mk _⟩
  have hC : Continuous (e.symm ∘ c) := e.symm.continuous.comp c.continuous
  apply Auxiliary.Topology.not_injective_continuous_circle_real (e.symm ∘ c) hC
  intro z w hzw
  exact hinj (congrArg Subtype.val (e.symm.injective hzw))

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- An actual embedded original boundary circle is essential: a nullhomotopy
would lift it into one genuine complete native line and embed Circle in R. -/
theorem OriginalGeodesicBoundaryInput.stabilizerBoundary_circle_not_nullhomotopic
    (c : C(Circle, input.stabilizerSurface)) (hinj : Function.Injective c)
    (hbd : range c ⊆ input.stabilizerInclusion '' (U : Set S)ᶜ) : ¬ c.Nullhomotopic := by
  intro hnull
  obtain ⟨f, hf⟩ := Auxiliary.Topology.exists_cover_lift_of_nullhomotopic
    input.stabilizerModel.halfPlaneCover_covering input.stabilizerModel.halfPlaneCover_surjective c hnull
  have hmem (z : Circle) : f z ∈ frontier input.doubleOriginalLift := by
    rw [input.stabilizerHalfPlane_frontier_preimage]
    change input.stabilizerModel.halfPlaneCover (f z) ∈ input.stabilizerInclusion '' (U : Set S)ᶜ
    have heq : input.stabilizerModel.halfPlaneCover (f z) = c z := congrFun hf z
    exact heq.symm ▸ hbd (mem_range_self z)
  obtain ⟨L, _hzL, hL⟩ := exists_line_component_of_closed_locally_lines isClosed_frontier
    input.stabilizerFrontier_native_line_germ (f 1) (hmem 1)
  have hsub : range f ⊆ connectedComponentIn (frontier input.doubleOriginalLift) (f 1) :=
    (isPreconnected_range f.continuous).subset_connectedComponentIn (mem_range_self 1)
      (fun _ hw => by obtain ⟨z, rfl⟩ := hw; exact hmem z)
  have hLf (z : Circle) : f z ∈ L.carrier := by
    rw [← hL]
    exact hsub (mem_range_self z)
  apply L.not_injective_circle_map f hLf
  intro z w hzw
  apply hinj
  exact (congrFun hf z).symm.trans
    ((congrArg input.stabilizerModel.halfPlaneCover hzw).trans (congrFun hf w))

/-- The real finite retained boundary census now consists of essential simple
circles on the same constructed extension, without any essentiality certificate. -/
theorem OriginalBorderedHyperbolicInput.exists_stabilizerBoundary_essential_circles
    (input : OriginalBorderedHyperbolicInput U A) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Fin n → EssentialSimpleCircle input.stabilizerSurface,
      Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)) ∧
      input.stabilizerModel.discCover '' frontier input.stabilizerRegion = ⋃ i, range (c i).val := by
  obtain ⟨n, c, hinj, hdis, hfront⟩ := input.exists_stabilizerFrontier_circles
  have hbd (i : Fin n) : range (c i) ⊆ input.stabilizerInclusion '' (U : Set S)ᶜ := by
    intro y hy
    have hF : y ∈ input.stabilizerModel.discCover '' frontier input.stabilizerRegion :=
      hfront.symm ▸ mem_iUnion.mpr ⟨i, hy⟩
    rwa [input.stabilizerRegion_frontier_image] at hF
  let cE : Fin n → EssentialSimpleCircle input.stabilizerSurface := fun i =>
    ⟨c i, hinj i, input.stabilizerBoundary_circle_not_nullhomotopic (c i) (hinj i) (hbd i)⟩
  obtain ⟨s, hs⟩ := input.boundary_nonempty
  have hF : input.stabilizerInclusion s ∈ input.stabilizerModel.discCover '' frontier input.stabilizerRegion := by
    rw [input.stabilizerRegion_frontier_image]
    exact ⟨s, hs, rfl⟩
  have hi : ∃ i : Fin n, input.stabilizerInclusion s ∈ range (c i) := mem_iUnion.mp (hfront ▸ hF)
  obtain ⟨i, _hi⟩ := hi
  refine ⟨n, lt_of_le_of_lt (Nat.zero_le i.val) i.isLt, cE, hdis, ?_⟩
  exact hfront

end LowDimensionalTopology.Geometry.Surfaces
