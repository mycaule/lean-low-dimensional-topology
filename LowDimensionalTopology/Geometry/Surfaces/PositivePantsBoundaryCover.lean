module

public import LowDimensionalTopology.Geometry.Surfaces.PositiveGeodesicPantsSelection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PositiveCrossingPartners
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeBoundaryByPositivePants

/-! Genuine Dehn growth supplies a positive geodesic pants cover of the
original boundary. Together with the original pants chart this identifies
the entire projective Fricke remainder, with all zero coordinates retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Growth is the sole extra input: positive crossing partners and the
fixed-class property for disjoint curves are established theorems. -/
theorem exists_positive_geodesic_pants_of_dehnGrowth
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (f : NonzeroNonnegativeSpectrum X)
    (hgrowth : PositiveBoundaryDehnGrowth R hg hR hGeom f) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      ∀ j, 0 < (f.val (L j).freeClass : ℝ) :=
  exists_positive_geodesic_pants_of_twist_data R hg hR hGeom f
    (hasPositiveCrossingPartners_of_dehnGrowth R hg hR hGeom f hgrowth)
    (zeroIntersectionDehnClassesFixed R hg hR hGeom) hgrowth

/-- Eventual positive growth along actual original twists suffices for
the full cover by actual positive geodesic pants coordinate domains. -/
theorem originalThurstonBoundary_positive_pants_cover_of_dehnGrowth
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (hgrowth : ∀ f : NonzeroNonnegativeSpectrum X,
      projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom →
      PositiveBoundaryDehnGrowth R hg hR hGeom f)
    (w : ProjectiveNonnegativeSpectrum X) (hw : w ∈ originalThurstonBoundary R hg hR hGeom) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      w ∈ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) :=
  originalThurstonBoundary_positive_pants_cover_of_twist_data R hg hR hGeom
    (fun f hf => hasPositiveCrossingPartners_of_dehnGrowth R hg hR hGeom f (hgrowth f hf))
    (zeroIntersectionDehnClassesFixed R hg hR hGeom) hgrowth w hw

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (hgrowth : ∀ f : NonzeroNonnegativeSpectrum X,
      projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom →
      PositiveBoundaryDehnGrowth R hg hR hGeom f)

include hgrowth

/-- The original intersection boundary is covered by the projectivized
positive pants locus; no hypothesis concerns hypothetical extra rays. -/
theorem originalThurstonBoundary_subset_positivePantsLocus_of_dehnGrowth :
    originalThurstonBoundary R hg hR hGeom ⊆
      projectivizeNonnegativeSpectrum '' positivePantsLocus R hg hR := by
  rintro w hw
  obtain ⟨f, rfl⟩ := Quotient.exists_rep w
  obtain ⟨L, hL, hdecomp, hpos⟩ := exists_positive_geodesic_pants_of_dehnGrowth
    R hg hR hGeom f (hgrowth f hw)
  exact ⟨f, ⟨L, hL, hdecomp, hpos⟩, rfl⟩

variable {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

/-- With the stated original pants chart, actual Dehn growth identifies
the full new-point remainder with the exact original intersection boundary. -/
theorem fricke_remainder_eq_of_pants_chart_and_dehnGrowth
    (a₀ : EssentialSimpleFreeClass X)
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA hAlt hGeom) :
    frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ \
      range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀) =
      originalThurstonBoundary R hg hR hGeom :=
  fricke_remainder_eq_of_positive_pants R hg hR hA hAlt hGeom a₀ H
    (originalThurstonBoundary_subset_positivePantsLocus_of_dehnGrowth R hg hR hGeom hgrowth)

/-- The projective closure has exactly the original Fricke interior and
the original intersection boundary, disjointly, and is compact. Only the
specified original pants chart and Dehn growth remain as inputs. -/
theorem fricke_closure_decomposition_of_pants_chart_and_dehnGrowth
    (a₀ : EssentialSimpleFreeClass X)
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA hAlt hGeom) :
    frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ =
      range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀) ∪
        originalThurstonBoundary R hg hR hGeom ∧
    Disjoint (range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀))
      (originalThurstonBoundary R hg hR hGeom) ∧
    IsCompact (frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀) := by
  have heq := fricke_remainder_eq_of_pants_chart_and_dehnGrowth R hg hR hGeom hgrowth hA hAlt a₀ H
  refine ⟨?_, frickeProjectiveMarkedLengthSpectrum_disjoint_originalThurstonBoundary
    R hg hR hA hAlt hGeom a₀, isCompact_frickeMarkedLengthSpectrumProjectiveClosure
      R hg hR hA hAlt a₀⟩
  ext w
  constructor
  · intro hw
    by_cases hi : w ∈ range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀)
    · exact Or.inl hi
    · exact Or.inr (heq ▸ (show w ∈ _ \
        range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀) from ⟨hw, hi⟩))
  · rintro (hi | hb)
    · exact subset_closure hi
    · exact (originalThurstonBoundary_subset_fricke_remainder R hg hR hA hAlt hGeom a₀ hb).1

end LowDimensionalTopology.Geometry.Teichmuller
