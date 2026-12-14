module

public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsBoundaryCover
public import LowDimensionalTopology.Geometry.Surfaces.GeneralFiniteDehnPositivity

/-! Every ray in the original intersection boundary has an actual positive
geodesic pants system. Therefore the original pants chart alone identifies
the entire projective Fricke remainder with the original boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual original boundary needs no additional positivity or twist
growth assumption to admit a positive geodesic pants system. -/
theorem exists_positive_geodesic_pants_of_mem_originalThurstonBoundary
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      ∀ j, 0 < (f.val (L j).freeClass : ℝ) :=
  exists_positive_geodesic_pants_of_dehnGrowth R hg hR hGeom f
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR hGeom f hf)

/-- Positive actual geodesic pants coordinate domains cover the whole
original intersection boundary on the unchanged original surface. -/
theorem originalThurstonBoundary_positive_pants_cover
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (w : ProjectiveNonnegativeSpectrum X) (hw : w ∈ originalThurstonBoundary R hg hR hGeom) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      w ∈ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) :=
  originalThurstonBoundary_positive_pants_cover_of_dehnGrowth R hg hR hGeom
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR hGeom) w hw

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)

/-- Every original boundary ray belongs to the actual positive pants
locus, with no geometric selection premise remaining. -/
theorem originalThurstonBoundary_subset_positivePantsLocus :
    originalThurstonBoundary R hg hR hGeom ⊆
      projectivizeNonnegativeSpectrum '' positivePantsLocus R hg hR :=
  originalThurstonBoundary_subset_positivePantsLocus_of_dehnGrowth R hg hR hGeom
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR hGeom)

variable {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

/-- The original pants-spectrum chart is the sole remaining chart input
for identifying all new Fricke rays with the original intersection boundary. -/
theorem fricke_remainder_eq_of_pants_chart (a₀ : EssentialSimpleFreeClass X)
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA hAlt hGeom) :
    frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ \
      range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀) =
      originalThurstonBoundary R hg hR hGeom :=
  fricke_remainder_eq_of_positive_pants R hg hR hA hAlt hGeom a₀ H
    (originalThurstonBoundary_subset_positivePantsLocus R hg hR hGeom)

/-- Under the original pants chart, the entire original projective Fricke
closure is compact and is exactly its interior and intersection boundary,
with these two original subsets disjoint. -/
theorem fricke_closure_decomposition_of_pants_chart (a₀ : EssentialSimpleFreeClass X)
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA hAlt hGeom) :
    frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ =
      range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀) ∪
        originalThurstonBoundary R hg hR hGeom ∧
    Disjoint (range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀))
      (originalThurstonBoundary R hg hR hGeom) ∧
    IsCompact (frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀) :=
  fricke_closure_decomposition_of_pants_chart_and_dehnGrowth R hg hR hGeom
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR hGeom) hA hAlt a₀ H

end LowDimensionalTopology.Geometry.Teichmuller
