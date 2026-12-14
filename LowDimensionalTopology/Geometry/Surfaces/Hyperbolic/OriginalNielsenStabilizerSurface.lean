module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenClosedLiftQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting

/-!
# The actual stabilizer surface with the same original S and complex interior

The generic chosen-component construction is used for the double's true closed
positive original sheet, with no pants, openness, or compactness assumption.
The whole-disc quotient has the exact original lift stabilizer. The proved
closed-lift quotient defines a genuine inclusion of every original point and
a continuous retraction. Its actual projection to the double identifies the
original U/A analytically with its actual open image, in both directions.
The remaining full Nielsen boundary, metric, homotopy, and funnel obligations
are not assumed by this construction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

local notation "M₀" => input.doubleHyperbolicModel
local notation "P₀" => range (fun s : S =>
  (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ))

/-- The whole original disc with the exact stabilizer of the actual closed lift.
The generic API imposes no pants, openness, or compactness assumption on P₀. -/
abbrev OriginalGeodesicBoundaryInput.stabilizerSurface : Type :=
  PantsNielsenExtension M₀ P₀ input.doubleOriginalDiscAnchor

def OriginalGeodesicBoundaryInput.stabilizerRiemannSurface : RiemannSurface input.stabilizerSurface :=
  pantsNielsenExtensionRiemannSurface M₀ P₀ input.doubleOriginalDiscAnchor

def OriginalGeodesicBoundaryInput.stabilizerModel : HyperbolicSurfaceModel input.stabilizerRiemannSurface :=
  pantsNielsenExtensionModel M₀ P₀ input.doubleOriginalDiscAnchor

/-- The literal subgroup-induced projection to the same original double. -/
def OriginalGeodesicBoundaryInput.stabilizerProjection :
    C(input.stabilizerSurface, BoundaryDouble S (U : Set S)ᶜ) :=
  pantsNielsenExtensionProjection M₀ P₀ input.doubleOriginalDiscAnchor

/-- The exact closed-lift quotient maps to the whole-disc stabilizer surface
using its same representative, with no open-subset replacement. -/
def OriginalGeodesicBoundaryInput.stabilizerQuotientInclusion :
    C(input.doubleOriginalStableSubset.Quotient, input.stabilizerSurface) where
  toFun := Quotient.lift
    (fun z : input.doubleOriginalStableSubset.carrier =>
      input.stabilizerModel.discCover ⟨z.val, input.doubleOriginalStableSubset.subset_domain z.property⟩)
    (by
      intro z w h
      obtain ⟨g, hg⟩ := h
      apply Quotient.sound
      exact ⟨g, Subtype.ext hg⟩)
  continuous_toFun := by
    apply continuous_quot_lift
    have hinc : Continuous (fun z : input.doubleOriginalStableSubset.carrier =>
        (⟨z.val, input.doubleOriginalStableSubset.subset_domain z.property⟩ : extendedUnitDisc)) :=
      continuous_subtype_val.subtype_mk _
    exact input.stabilizerModel.discCover_covering.continuous.comp hinc

/-- Every point of the same original S, including its retained boundary, is
included by its already-proved exact stabilizer quotient homeomorphism. -/
def OriginalGeodesicBoundaryInput.stabilizerInclusion : C(S, input.stabilizerSurface) :=
  input.stabilizerQuotientInclusion.comp
    ⟨input.doubleOriginalStabilizerQuotientHomeomorph.symm,
      input.doubleOriginalStabilizerQuotientHomeomorph.symm.continuous⟩

theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_projection (s : S) :
    input.stabilizerProjection (input.stabilizerInclusion s) =
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ) := by
  have hq (q : input.doubleOriginalStableSubset.Quotient) :
      input.stabilizerProjection (input.stabilizerQuotientInclusion q) =
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ)
          (true, input.doubleOriginalStabilizerQuotientHomeomorph q) : BoundaryDouble S (U : Set S)ᶜ) := by
    induction q using Quotient.inductionOn with
    | h z =>
      exact input.doubleOriginalSphereProjection_cover z
  change input.stabilizerProjection
    (input.stabilizerQuotientInclusion (input.doubleOriginalStabilizerQuotientHomeomorph.symm s)) = _
  rw [hq, input.doubleOriginalStabilizerQuotientHomeomorph.apply_symm_apply]

/-- The actual projection followed by the literal fold is a continuous
retraction to the same original bordered surface. -/
def OriginalGeodesicBoundaryInput.stabilizerRetraction : C(input.stabilizerSurface, S) :=
  ⟨boundaryDoubleBase ∘ input.stabilizerProjection,
    boundaryDoubleBase_continuous.comp input.stabilizerProjection.continuous⟩

theorem OriginalGeodesicBoundaryInput.stabilizerRetraction_inclusion (s : S) :
    input.stabilizerRetraction (input.stabilizerInclusion s) = s := by
  change boundaryDoubleBase (input.stabilizerProjection (input.stabilizerInclusion s)) = s
  rw [input.stabilizerInclusion_projection]
  rfl

theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_isEmbedding :
    IsEmbedding input.stabilizerInclusion :=
  IsEmbedding.of_leftInverse input.stabilizerRetraction_inclusion
    input.stabilizerRetraction.continuous input.stabilizerInclusion.continuous

/-- The actual original complex interior, included without changing its atlas A. -/
def OriginalGeodesicBoundaryInput.stabilizerInteriorInclusion : C(U, input.stabilizerSurface) :=
  input.stabilizerInclusion.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem OriginalGeodesicBoundaryInput.stabilizerInteriorInclusion_analytic :
    RiemannAnalyticMap A input.stabilizerRiemannSurface.toRiemannAtlas
      input.stabilizerInteriorInclusion := by
  have hF : RiemannAnalyticMap input.stabilizerRiemannSurface.toRiemannAtlas input.doubleAtlas
      input.stabilizerProjection :=
    pantsNielsenExtensionProjection_analytic M₀ P₀ input.doubleOriginalDiscAnchor
  apply hF.of_comp_localHomeomorph
    (pantsNielsenExtensionProjection_isLocalHomeomorph M₀ P₀ input.doubleOriginalDiscAnchor)
    input.stabilizerInteriorInclusion.continuous
  have heq : input.stabilizerProjection ∘ input.stabilizerInteriorInclusion =
      boundaryDoubleInteriorSheet U true := by
    funext u
    exact input.stabilizerInclusion_projection u.val
  rw [heq]
  exact input.doubleInteriorSheet_analytic

theorem OriginalGeodesicBoundaryInput.stabilizerInteriorInclusion_isOpenEmbedding :
    IsOpenEmbedding input.stabilizerInteriorInclusion := by
  have hinj : Function.Injective input.stabilizerInteriorInclusion := by
    intro u v huv
    exact Subtype.ext (input.stabilizerInclusion_isEmbedding.injective huv)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    input.stabilizerInteriorInclusion.continuous hinj
    (input.stabilizerInteriorInclusion_analytic.isOpenMap_of_injective hinj)

def OriginalGeodesicBoundaryInput.stabilizerInteriorOpen : TopologicalSpace.Opens input.stabilizerSurface :=
  ⟨range input.stabilizerInteriorInclusion, input.stabilizerInteriorInclusion_isOpenEmbedding.isOpen_range⟩

def OriginalGeodesicBoundaryInput.stabilizerOriginalInterior : U ≃ₜ input.stabilizerInteriorOpen :=
  input.stabilizerInteriorInclusion_isOpenEmbedding.isEmbedding.toHomeomorph

theorem OriginalGeodesicBoundaryInput.stabilizerOriginalInterior_eq (u : U) :
    (input.stabilizerOriginalInterior u).val = input.stabilizerInclusion u.val := rfl

/-- The quotient's inherited open atlas is analytically identical to the same
original atlas A, not an independent uniformization of the interior. -/
theorem OriginalGeodesicBoundaryInput.stabilizerOriginalInterior_analytic :
    RiemannAnalyticMap A
      (letI := input.stabilizerRiemannSurface.toRiemannAtlas.toChartedSpace
       letI := input.stabilizerRiemannSurface.toRiemannAtlas.isManifold
       RiemannAtlas.ofManifold input.stabilizerInteriorOpen)
      input.stabilizerOriginalInterior := by
  let := input.stabilizerRiemannSurface.toRiemannAtlas.toChartedSpace
  let := input.stabilizerRiemannSurface.toRiemannAtlas.isManifold
  have hdiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
      (Subtype.val : input.stabilizerInteriorOpen → input.stabilizerSurface) := contMDiff_subtype_val
  have hq : RiemannAnalyticMap (RiemannAtlas.ofManifold input.stabilizerInteriorOpen)
      input.stabilizerRiemannSurface.toRiemannAtlas
      (Subtype.val : input.stabilizerInteriorOpen → input.stabilizerSurface) := by
    have h := riemannAnalyticMap_of_contMDiff_ofManifold hdiff
    simpa only [RiemannAtlas.ofManifold_toChartedSpace] using h
  apply hq.of_comp_localHomeomorph
    input.stabilizerInteriorOpen.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    input.stabilizerOriginalInterior.continuous
  exact input.stabilizerInteriorInclusion_analytic

theorem OriginalGeodesicBoundaryInput.stabilizerOriginalInterior_symm_analytic :
    RiemannAnalyticMap
      (letI := input.stabilizerRiemannSurface.toRiemannAtlas.toChartedSpace
       letI := input.stabilizerRiemannSurface.toRiemannAtlas.isManifold
       RiemannAtlas.ofManifold input.stabilizerInteriorOpen) A
      input.stabilizerOriginalInterior.symm := by
  let := input.stabilizerRiemannSurface.toRiemannAtlas.toChartedSpace
  let := input.stabilizerRiemannSurface.toRiemannAtlas.isManifold
  exact riemannAnalyticMap_homeomorph_symm input.stabilizerOriginalInterior
    input.stabilizerOriginalInterior_analytic

end LowDimensionalTopology.Geometry.Surfaces
