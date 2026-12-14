module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerRegion
public import Mathlib.Analysis.Complex.Circle

/-!
# The original retained circles and the exact frontier of the constructed region

The given finite presentation supplies actual disjoint embedded circles in
the same original retained deletion carrier. Its interior compatibility
transports their exact union to U complement in S. The boundary is compact
even when S has punctures. The same inclusion and native covering identify
these circles with the actual region frontier. Geodesicity and essentiality
are separate obligations, rather than hypotheses of this finite census.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

namespace FiniteRetainedBoundaryData
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  (D : FiniteRetainedBoundaryData R)

/-- Each actual retained coordinate circle is a continuous map into the same
literal deletion carrier, rather than only into the ambient closed surface. -/
def boundaryCircle (i : Fin D.circleCount) : C(Circle, D.Carrier) where
  toFun z := (D.boundary_retention i z.property).choose
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have heq : (fun z : Circle =>
        ((D.boundary_retention i z.property).choose : X)) =
        (fun z : Circle => (D.disks i).chart (z : ℂ)) := by
      funext z
      exact (D.boundary_retention i z.property).choose_spec
    change Continuous (fun z : Circle => ((D.boundary_retention i z.property).choose : X))
    erw [heq]
    exact (D.disks i).chart.continuousOn.comp_continuous continuous_subtype_val
      (fun z => (D.disks i).closedBall_subset_source (Metric.sphere_subset_closedBall z.property))

theorem boundaryCircle_coe (i : Fin D.circleCount) (z : Circle) :
    (D.boundaryCircle i z : X) = (D.disks i).chart (z : ℂ) :=
  (D.boundary_retention i z.property).choose_spec

theorem boundaryCircle_injective (i : Fin D.circleCount) :
    Function.Injective (D.boundaryCircle i) := by
  intro z w hzw
  apply Circle.ext
  have h := congrArg (Subtype.val : D.Carrier → X) hzw
  rw [D.boundaryCircle_coe, D.boundaryCircle_coe] at h
  exact (D.disks i).chart.injOn
    ((D.disks i).closedBall_subset_source (Metric.sphere_subset_closedBall z.property))
    ((D.disks i).closedBall_subset_source (Metric.sphere_subset_closedBall w.property)) h

theorem boundaryCircle_mem_closure (i : Fin D.circleCount) (z : Circle) :
    (D.boundaryCircle i z : X) ∈ closure (D.disks i).openDisk := by
  rw [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R, D.boundaryCircle_coe]
  exact ⟨(z : ℂ), Metric.sphere_subset_closedBall z.property, rfl⟩

theorem boundaryCircle_pairwise_disjoint :
    Pairwise (fun i j => Disjoint (range (D.boundaryCircle i)) (range (D.boundaryCircle j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro p ⟨z, hz⟩ ⟨w, hw⟩
  have hzi : (p : X) ∈ closure (D.disks i).openDisk := hz ▸ D.boundaryCircle_mem_closure i z
  have hwj : (p : X) ∈ closure (D.disks j).openDisk := hw ▸ D.boundaryCircle_mem_closure j w
  exact disjoint_left.mp (D.disjoint_closures hij) hzi hwj

/-- The same designated retained boundary is exactly the finite union of
these actual embedded circle ranges. -/
theorem boundaryCircle_union :
    {p : D.Carrier | (p : X) ∉ D.interiorOpen} = ⋃ i, range (D.boundaryCircle i) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, z, hz, he⟩ := (D.not_mem_interior_iff_boundary p).mp hp
    apply mem_iUnion.mpr
    refine ⟨i, ⟨(⟨z, hz⟩ : Circle), ?_⟩⟩
    apply Subtype.ext
    exact (D.boundaryCircle_coe i ⟨z, hz⟩).trans he
  · intro hp
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp hp
    apply (D.not_mem_interior_iff_boundary p).mpr
    exact ⟨i, (z : ℂ), z.property, (D.boundaryCircle_coe i z).symm.trans (congrArg Subtype.val hz)⟩

end FiniteRetainedBoundaryData

/-- A genuine finite retained deletion homeomorphism preserving the designated
interior gives exactly the original finite disjoint boundary-circle census. -/
theorem FiniteRetainedBoundaryData.exists_boundary_circles_of_homeomorph
    {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {R : ClosedRiemannSurface X} (D : FiniteRetainedBoundaryData R)
    (U : TopologicalSpace.Opens S) (E : D.Carrier ≃ₜ S) (e : D.interiorOpen ≃ₜ U)
    (hcompat : ∀ x, E (D.interiorToCarrier x) = (e x : S)) :
    ∃ n : ℕ, ∃ c : Fin n → C(Circle, S),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (U : Set S)ᶜ = ⋃ i, range (c i) := by
  let c : Fin D.circleCount → C(Circle, S) := fun i => (ContinuousMap.ofClass E).comp (D.boundaryCircle i)
  have hiff (p : D.Carrier) : E p ∈ U ↔ (p : X) ∈ D.interiorOpen := by
    constructor
    · intro hp
      let x : D.interiorOpen := e.symm ⟨E p, hp⟩
      have hx : E (D.interiorToCarrier x) = E p :=
        (hcompat x).trans (congrArg Subtype.val (e.apply_symm_apply ⟨E p, hp⟩))
      have he : D.interiorToCarrier x = p := E.injective hx
      exact (congrArg Subtype.val he) ▸ x.property
    · intro hp
      let x : D.interiorOpen := ⟨p.val, hp⟩
      have hx : D.interiorToCarrier x = p := Subtype.ext rfl
      have he : E p = (e x : S) := (congrArg E hx).symm.trans (hcompat x)
      exact he.symm ▸ (e x).property
  refine ⟨D.circleCount, c, (fun i => E.injective.comp (D.boundaryCircle_injective i)), ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro s ⟨z, hz⟩ ⟨w, hw⟩
    have hzw : D.boundaryCircle i z = D.boundaryCircle j w := E.injective (hz.trans hw.symm)
    exact disjoint_left.mp (D.boundaryCircle_pairwise_disjoint hij) ⟨z, rfl⟩ ⟨w, hzw.symm⟩
  · ext s
    constructor
    · intro hs
      have hp : (E.symm s : X) ∉ D.interiorOpen := by
        intro h
        exact hs ((E.apply_symm_apply s) ▸ (hiff (E.symm s)).mpr h)
      have hp' : E.symm s ∈ {p : D.Carrier | (p : X) ∉ D.interiorOpen} := hp
      rw [D.boundaryCircle_union] at hp'
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hp'
      apply mem_iUnion.mpr
      refine ⟨i, z, ?_⟩
      change E (D.boundaryCircle i z) = s
      exact (congrArg E hz).trans (E.apply_symm_apply s)
    · intro hs
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hs
      intro hsu
      have hi : (D.boundaryCircle i z : X) ∈ D.interiorOpen :=
        (hiff (D.boundaryCircle i z)).mp (hz.symm ▸ hsu)
      have hb : (D.boundaryCircle i z : X) ∉ D.interiorOpen := by
        apply (D.not_mem_interior_iff_boundary _).mpr
        exact ⟨i, (z : ℂ), z.property, (D.boundaryCircle_coe i z).symm⟩
      exact hb hi

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- The given finite retained presentation produces actual pairwise disjoint
embedded circles covering exactly the original retained boundary. -/
theorem OriginalBorderedHyperbolicInput.exists_originalBoundary_circles
    (input : OriginalBorderedHyperbolicInput U A) :
    ∃ n : ℕ, ∃ c : Fin n → C(Circle, S),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (U : Set S)ᶜ = ⋃ i, range (c i) := by
  obtain ⟨X, tX, R, D, E, e, hcompat⟩ := input.finite_presentation
  exact D.exists_boundary_circles_of_homeomorph U E e hcompat

/-- The actual retained boundary is compact, even when the original surface
has punctures and is not compact. -/
theorem OriginalBorderedHyperbolicInput.isCompact_originalBoundary
    (input : OriginalBorderedHyperbolicInput U A) :
    IsCompact ((U : Set S)ᶜ) := by
  obtain ⟨n, c, _hinj, _hdis, hbd⟩ := input.exists_originalBoundary_circles
  rw [hbd]
  exact isCompact_iUnion (fun i => isCompact_range (c i).continuous)

/-- The same original retained boundary is the actual frontier in Y. -/
theorem OriginalGeodesicBoundaryInput.stabilizerFrontier_eq_originalBoundary :
    frontier (range input.stabilizerInclusion) = input.stabilizerInclusion '' (U : Set S)ᶜ := by
  rw [input.isClosed_stabilizerInclusion_range.frontier_eq, input.interior_stabilizerInclusion_range]
  ext y
  constructor
  · rintro ⟨⟨s, hs⟩, hnot⟩
    refine ⟨s, ?_, hs⟩
    intro hsu
    exact hnot ⟨⟨s, hsu⟩, hs⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, rfl⟩, ?_⟩
    rintro ⟨u, hu⟩
    have hus : u.val = s := input.stabilizerInclusion_isEmbedding.injective hu
    exact hs (hus ▸ u.property)

/-- The unchanged native disc covering has precisely the original boundary
above the actual frontier of the constructed region. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_frontier_preimage :
    frontier input.stabilizerRegion =
      input.stabilizerModel.discCover ⁻¹' (input.stabilizerInclusion '' (U : Set S)ᶜ) := by
  have h := input.stabilizerModel.discCover_covering.isLocalHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage
    input.stabilizerModel.discCover_covering.continuous (s := range input.stabilizerInclusion)
  rw [input.stabilizerRegion_preimage, input.stabilizerFrontier_eq_originalBoundary] at h
  exact h.symm

theorem OriginalGeodesicBoundaryInput.stabilizerRegion_frontier_image :
    input.stabilizerModel.discCover '' frontier input.stabilizerRegion =
      input.stabilizerInclusion '' (U : Set S)ᶜ := by
  rw [input.stabilizerRegion_frontier_preimage]
  exact input.stabilizerModel.discCover_surjective.image_preimage _

/-- A genuine finite disjoint family of embedded circles is already the exact
frontier image in the same extension. Geodesicity and essentiality remain
separate obligations, rather than hypotheses on this finite census. -/
theorem OriginalBorderedHyperbolicInput.exists_stabilizerFrontier_circles
    (input : OriginalBorderedHyperbolicInput U A) :
    ∃ n : ℕ, ∃ c : Fin n → C(Circle, input.stabilizerSurface),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      input.stabilizerModel.discCover '' frontier input.stabilizerRegion = ⋃ i, range (c i) := by
  obtain ⟨n, c, hinj, hdis, hbd⟩ := input.exists_originalBoundary_circles
  let cY : Fin n → C(Circle, input.stabilizerSurface) := fun i => input.stabilizerInclusion.comp (c i)
  refine ⟨n, cY, fun i => input.stabilizerInclusion_isEmbedding.injective.comp (hinj i), ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨z, hz⟩ ⟨w, hw⟩
    have hzw : c i z = c j w := input.stabilizerInclusion_isEmbedding.injective (hz.trans hw.symm)
    exact disjoint_left.mp (hdis hij) ⟨z, rfl⟩ ⟨w, hzw.symm⟩
  · calc
      input.stabilizerModel.discCover '' frontier input.stabilizerRegion =
          input.stabilizerInclusion '' (U : Set S)ᶜ := input.stabilizerRegion_frontier_image
      _ = input.stabilizerInclusion '' (⋃ i, range (c i)) :=
        congrArg (fun Q : Set S => input.stabilizerInclusion '' Q) hbd
      _ = ⋃ i, input.stabilizerInclusion '' range (c i) := image_iUnion
      _ = ⋃ i, range (cY i) := by
        congr 1
        funext i
        ext y
        constructor
        · rintro ⟨s, ⟨z, rfl⟩, hs⟩
          exact ⟨z, hs⟩
        · rintro ⟨z, rfl⟩
          exact ⟨c i z, ⟨z, rfl⟩, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
