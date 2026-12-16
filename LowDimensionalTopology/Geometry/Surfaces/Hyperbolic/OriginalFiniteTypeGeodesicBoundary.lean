module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryMulticurve
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedConformalPresentation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNielsenCore

/-! The original finite retained conformal presentation gives the actual
geodesic boundary and its same-group core containment without finite area. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian
open LowDimensionalTopology.Geometry.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- Every actual retained boundary component supplied by the original
finite conformal presentation is a genuine essential closed geodesic of
the exact stabilizer model. No finite-area or finite-CW input is required. -/
theorem OriginalGeodesicBoundaryInput.exists_stabilizerGeodesicBoundary_of_finite_presentation
    (hfinite : HasFiniteRetainedConformalPresentation U A) :
    ∃ C : Set (EssentialSimpleCircle input.stabilizerSurface),
      C.Finite ∧ C.Nonempty ∧ IsGeodesicMulticurve input.stabilizerModel C ∧
      hubbardCurveUnion C = input.stabilizerInclusion '' (U : Set S)ᶜ := by
  classical
  obtain ⟨X, tX, R, D, E, e, hcompat, _hEa, _heia⟩ := hfinite
  obtain ⟨n, c, hinj, hdis, hbd⟩ := D.exists_boundary_circles_of_homeomorph U E e hcompat
  let cY : Fin n → C(Circle, input.stabilizerSurface) := fun i =>
    input.stabilizerInclusion.comp (c i)
  have hcYinj (i : Fin n) : Function.Injective (cY i) :=
    input.stabilizerInclusion_isEmbedding.injective.comp (hinj i)
  have hcYbd (i : Fin n) : range (cY i) ⊆ input.stabilizerInclusion '' (U : Set S)ᶜ := by
    rintro y ⟨z, rfl⟩
    refine ⟨c i z, ?_, rfl⟩
    rw [hbd]
    exact mem_iUnion.mpr ⟨i, mem_range_self z⟩
  let cE : Fin n → EssentialSimpleCircle input.stabilizerSurface := fun i =>
    ⟨cY i, hcYinj i, input.stabilizerBoundary_circle_not_nullhomotopic (cY i) (hcYinj i) (hcYbd i)⟩
  have hcEdis : Pairwise (fun i j => Disjoint (range (cE i).val) (range (cE j).val)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨z, hz⟩ ⟨w, hw⟩
    have he : c i z = c j w := input.stabilizerInclusion_isEmbedding.injective (hz.trans hw.symm)
    exact disjoint_left.mp (hdis hij) ⟨z, rfl⟩ ⟨w, he.symm⟩
  have hUnion : (⋃ i, range (cE i).val) = input.stabilizerInclusion '' (U : Set S)ᶜ := by
    calc
      (⋃ i, range (cE i).val) = ⋃ i, input.stabilizerInclusion '' range (c i) :=
        iUnion_congr fun i => range_comp input.stabilizerInclusion (c i)
      _ = input.stabilizerInclusion '' (⋃ i, range (c i)) := image_iUnion.symm
      _ = input.stabilizerInclusion '' (U : Set S)ᶜ :=
        congrArg (fun Q : Set S => input.stabilizerInclusion '' Q) hbd.symm
  have hfront : input.stabilizerModel.discCover '' frontier input.stabilizerRegion =
      ⋃ i, range (cE i).val := input.stabilizerRegion_frontier_image.trans hUnion.symm
  obtain ⟨s, hs⟩ := input.boundary_nonempty
  have hmem : input.stabilizerInclusion s ∈ ⋃ i, range (cE i).val := by
    rw [hUnion]
    exact mem_image_of_mem _ hs
  obtain ⟨i, _hi⟩ := mem_iUnion.mp hmem
  have hCU : hubbardCurveUnion (range cE) = ⋃ i, range (cE i).val := by
    unfold hubbardCurveUnion
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c, ⟨i, rfl⟩, hy⟩
      exact ⟨i, hy⟩
    · rintro ⟨i, hy⟩
      exact ⟨cE i, ⟨i, rfl⟩, hy⟩
  exact ⟨range cE, finite_range cE, ⟨cE i, mem_range_self i⟩,
    input.stabilizerBoundaryFamily_isGeodesicMulticurve cE hcEdis hfront, hCU.trans hUnion⟩

/-- The actual lifted frontier lies in the same-group closed Nielsen core;
the closed geodesics are produced from the original finite presentation. -/
theorem OriginalGeodesicBoundaryInput.stabilizerFrontier_subset_closedCore_of_finite_presentation
    (hfinite : HasFiniteRetainedConformalPresentation U A)
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group) :
    frontier input.stabilizerRegion ⊆
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup input.stabilizerModel) hNE) := by
  obtain ⟨C, _hCfin, _hCne, hgeo, hboundary⟩ :=
    input.exists_stabilizerGeodesicBoundary_of_finite_presentation hfinite
  intro z hz
  have hbd : input.stabilizerModel.discCover z ∈ hubbardCurveUnion C := by
    rw [hboundary]
    exact (Set.ext_iff.mp input.stabilizerRegion_frontier_preimage z).mp hz
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp hbd
  obtain ⟨q, hq⟩ := hgeo.2 c hc
  have hzcore := q.trace_subset_modelConvexCore hNE (hq.symm ▸ hzc)
  exact (Set.ext_iff.mp (input.stabilizerModel.preimage_modelConvexCore hNE) z).mp hzcore

end LowDimensionalTopology.Geometry.Surfaces
