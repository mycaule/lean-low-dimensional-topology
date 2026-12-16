module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenConstructedGeodesicRegion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerDeformation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFunnelStandardCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExteriorPieces
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtension

/-! Assemble the original Nielsen extension from its actual constructed
region, original analytic inclusion and metric, and all actual exterior funnels. -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian
open LowDimensionalTopology.Geometry.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

/-- The actual included original surface minus its original complex
interior is exactly its retained finite boundary circle union. -/
theorem OriginalBorderedHyperbolicInput.stabilizerOriginal_boundary_eq :
    (input.stabilizerModel.discCover '' input.stabilizerRegion) \
      (input.stabilizerInteriorOpen : Set input.stabilizerSurface) =
        hubbardCurveUnion input.stabilizerBoundary := by
  rw [input.stabilizerRegion_image]
  have hboundary : hubbardCurveUnion input.stabilizerBoundary =
      input.stabilizerInclusion '' (U : Set S)ᶜ :=
    input.exists_stabilizerGeodesicBoundary.choose_spec.2.2.2
  rw [hboundary]
  change range input.stabilizerInclusion \ range input.stabilizerInteriorInclusion = _
  ext y
  constructor
  · rintro ⟨⟨s, rfl⟩, hnot⟩
    refine ⟨s, ?_, rfl⟩
    intro hs
    exact hnot ⟨⟨s, hs⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, rfl⟩, ?_⟩
    rintro ⟨u, hu⟩
    have he : u.val = s := input.stabilizerInclusion_isEmbedding.injective hu
    exact hs (he ▸ u.property)

/-- Each actual indexed exterior has its own original convex cut and
standard half-annulus, produced by the actual canonical funnel geometry. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExterior_standard_data
    (c : input.stabilizerBoundary) :
    ∃ hconv : HConvex
      ((pantsNielsenExtensionModel input.stabilizerModel (input.stabilizerExteriorIndex c).val
        (input.stabilizerExteriorSeed c)).halfPlaneCover ⁻¹'
          pantsNielsenKernel input.stabilizerModel (input.stabilizerExteriorIndex c).val
            (input.stabilizerExteriorSeed c)),
      HubbardHalfAnnulusAlternative
        (hubbardConvexCutCompletion input.stabilizerModel (input.stabilizerExteriorIndex c).val
          (input.stabilizerExteriorSeed c) (input.stabilizerExteriorIndex_isOpen c)
            (input.stabilizerExteriorIndex_isPathConnected c) hconv) :=
  originalNielsenFunnel_standard_completion input.stabilizerModel
    input.stabilizerGroup_nonElementary input.stabilizerGroup_finitely_generated
    (input.stabilizerExteriorLine c) (input.stabilizerExteriorLine_mem c)
    input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem
    (input.stabilizerExteriorIndex c).val (input.stabilizerExteriorSeed c)
    (input.stabilizerExteriorIndex_isOpen c) (input.stabilizerExteriorIndex_isPathConnected c)
    (input.stabilizerExterior_chosen_component c)

/-- The completion is on the literal original cut, with its retained
closed side and original full BV metric. -/
def OriginalBorderedHyperbolicInput.stabilizerExteriorCompleted
    (c : input.stabilizerBoundary) :
    HubbardCutCompletion input.stabilizerModel (input.stabilizerExteriorIndex c).val
      (input.stabilizerExteriorSeed c) :=
  hubbardConvexCutCompletion input.stabilizerModel (input.stabilizerExteriorIndex c).val
    (input.stabilizerExteriorSeed c) (input.stabilizerExteriorIndex_isOpen c)
      (input.stabilizerExteriorIndex_isPathConnected c) (input.stabilizerExterior_standard_data c).choose

theorem OriginalBorderedHyperbolicInput.stabilizerExteriorCompleted_standard
    (c : input.stabilizerBoundary) :
    HubbardHalfAnnulusAlternative (input.stabilizerExteriorCompleted c) :=
  (input.stabilizerExterior_standard_data c).choose_spec

/-- Every retained boundary of every actual exterior is precisely the
same original boundary circle, with no missing or added points. -/
theorem OriginalBorderedHyperbolicInput.stabilizerExteriorCompleted_boundary
    (c : input.stabilizerBoundary) :
    (input.stabilizerExteriorCompleted c).projection ''
      (range (input.stabilizerExteriorCompleted c).inclusion)ᶜ = range c.val.val :=
  (originalNielsenFunnel_completed_boundary input.stabilizerModel input.stabilizerGroup_nonElementary
    (input.stabilizerExteriorLine c) (input.stabilizerExteriorLine_mem c)
    input.stabilizerNielsenPoint input.stabilizerNielsenPoint_mem
    (input.stabilizerExteriorIndex c).val (input.stabilizerExteriorSeed c)
    (input.stabilizerExteriorIndex_isOpen c) (input.stabilizerExterior_chosen_component c)
    (input.stabilizerExteriorCompleted c)).trans (input.stabilizerExteriorLine_projection c)

/-- The complete original Nielsen extension is constructed from the
given bordered input alone. Every original point, its analytic interior,
the full metric and deformation, and every outward funnel are retained. -/
def OriginalBorderedHyperbolicInput.stabilizerNielsenExtension :
    OriginalNielsenExtension input input.stabilizerModel where
  toOriginalGeodesicBoundaryRegion := input.stabilizerGeodesicRegion
  original := input.stabilizerOriginal
  interiorOpen := input.stabilizerInteriorOpen
  interiorOpen_eq := input.stabilizerRegion_interior_image.symm
  originalInterior := input.stabilizerOriginalInterior
  originalInterior_eq := fun _ => rfl
  interior_analytic := input.stabilizerOriginalInterior_analytic
  interior_inverse_analytic := input.stabilizerOriginalInterior_symm_analytic
  boundary_eq := input.stabilizerOriginal_boundary_eq
  distance_original := input.stabilizerOriginal_hubbard_distance
  metric := input.stabilizerModel.metricSpace
  topology_eq := rfl
  complete := input.stabilizerMetric_complete
  distance_whole := input.stabilizerWhole_hubbard_distance
  inclusion := input.stabilizerInclusion
  inclusion_eq := fun s => (input.stabilizerOriginal_eq s).symm
  isometric_original := input.stabilizerInclusion_isometry
  retraction := input.stabilizerRetraction
  retraction_inclusion := input.stabilizerRetraction_inclusion
  retract_homotopy := input.stabilizerDeformation
  exterior := input.stabilizerExteriorIndex
  exterior_injective := input.stabilizerExteriorIndex_injective
  exterior_union := input.stabilizerExterior_union
  seeds := input.stabilizerExteriorSeed
  completed := input.stabilizerExteriorCompleted
  standard_funnel := input.stabilizerExteriorCompleted_standard
  exterior_boundary := input.stabilizerExteriorCompleted_boundary
  infinite_area := input.stabilizerModel_area_univ_eq_top

/-- The unchanged original existence contract, with no added certificate
or compactness premise, is now an output of the actual construction. -/
theorem originalBorderedNielsenExtensionExistence :
    ∀ (S : Type) (tS : TopologicalSpace S),
      letI := tS
      ∀ (U : TopologicalSpace.Opens S) (A : RiemannAtlas U)
        (input : OriginalBorderedHyperbolicInput U A),
        ∃ (Y : Type) (tY : TopologicalSpace Y),
          letI := tY
          ∃ (RY : RiemannSurface Y) (M : HyperbolicSurfaceModel RY),
            Nonempty (OriginalNielsenExtension input M) := by
  intro S tS U A input
  exact ⟨input.stabilizerSurface, inferInstance, input.stabilizerRiemannSurface,
    input.stabilizerModel, ⟨input.stabilizerNielsenExtension⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
