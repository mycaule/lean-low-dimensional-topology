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
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      ∀ j, 0 < (f.val (L j).freeClass : ℝ) :=
  exists_positive_geodesic_pants_of_dehnGrowth R hg hR f
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR f hf)

/-- Positive actual geodesic pants coordinate domains cover the whole
original intersection boundary on the unchanged original surface. -/
theorem originalThurstonBoundary_positive_pants_cover
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (w : ProjectiveNonnegativeSpectrum X) (hw : w ∈ originalThurstonBoundary R hg hR) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      w ∈ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) :=
  originalThurstonBoundary_positive_pants_cover_of_dehnGrowth R hg hR
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR) w hw

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)

/-- Every original boundary ray belongs to the actual positive pants
locus, with no geometric selection premise remaining. -/
theorem originalThurstonBoundary_subset_positivePantsLocus :
    originalThurstonBoundary R hg hR ⊆
      projectivizeNonnegativeSpectrum '' positivePantsLocus R hg hR :=
  originalThurstonBoundary_subset_positivePantsLocus_of_dehnGrowth R hg hR
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR)

variable {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (Geometry.Teichmuller.NormalizedCanonicalFuchsianModel (R := R) (Nat.lt_of_succ_le hg) e m))

/-- The original pants-spectrum chart is the sole remaining chart input
for identifying all new Fricke rays with the original intersection boundary. -/
theorem fricke_remainder_eq_of_pants_chart (a₀ : EssentialSimpleFreeClass X)
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA) :
    frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA a₀ \
      range (frickeProjectiveMarkedLengthSpectrum R hg hR hA a₀) =
      originalThurstonBoundary R hg hR :=
  fricke_remainder_eq_of_positive_pants R hg hR hA a₀ H
    (originalThurstonBoundary_subset_positivePantsLocus R hg hR)

/-- Under the original pants chart, the entire original projective Fricke
closure is compact and is exactly its interior and intersection boundary,
with these two original subsets disjoint. -/
theorem fricke_closure_decomposition_of_pants_chart (a₀ : EssentialSimpleFreeClass X)
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA) :
    frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA a₀ =
      range (frickeProjectiveMarkedLengthSpectrum R hg hR hA a₀) ∪
        originalThurstonBoundary R hg hR ∧
    Disjoint (range (frickeProjectiveMarkedLengthSpectrum R hg hR hA a₀))
      (originalThurstonBoundary R hg hR) ∧
    IsCompact (frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA a₀) :=
  fricke_closure_decomposition_of_pants_chart_and_dehnGrowth R hg hR
    (positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR) hA a₀ H

end LowDimensionalTopology.Geometry.Teichmuller
