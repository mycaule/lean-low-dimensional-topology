module

public import LowDimensionalTopology.Geometry.Surfaces.FillingPositiveSpectrumCompactness
public import LowDimensionalTopology.Geometry.Surfaces.MarkedIntersectionCollarBound
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrumCompactification
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockExistence

/-! Compact filling-length sublevels on the whole original native Fricke image. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- For every finite topologically filling family of original simple
classes, a bound on its total actual marked length defines a compact subset
of the entire native Fricke image. Neither positivity of the bound nor a
separate lower length bound is assumed. -/
theorem isCompact_fricke_filling_length_sublevel
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (F : Finset (EssentialSimpleFreeClass X))
    (hfill : ∀ a, ∃ b ∈ F, 0 < geometricIntersectionNumber R hg hR hGeom a b)
    (B : ℝ) :
    IsCompact {x : nativeFrickeImage hA |
      ∑ a ∈ F, (frickeMarkedLengthSpectrum R hg hR hA hAlt x a : ℝ) ≤ B} := by
  let := nativeFrickeTopology hA
  let L := frickeMarkedLengthSpectrum R hg hR hA hAlt
  have hproper : IsProperMap L :=
    (frickeMarkedLengthSpectrum_properEmbedding_proved R hg hR hA hAlt).2
  apply isCompact_filling_positive_spectrum_sublevel L hproper F _ _ B
  · intro a
    refine ⟨2 * ((∑ b ∈ F, (geometricIntersectionNumber R hg hR hGeom a b : ℝ)) + 1),
      by positivity, ?_⟩
    intro x
    change (markedLengthSpectrum R hg hR ((nativeFrickeHomeomorph hA hAlt).symm x) a : ℝ) ≤ _
    exact markedLengthSpectrum_le_filling_sum_of_geometric_bound R hg hR
      (fillingLengthBoundInGenus_proved g hg) hGeom F hfill a
      ((nativeFrickeHomeomorph hA hAlt).symm x)
  · intro a
    obtain ⟨b, hb, hpos⟩ := hfill a
    refine ⟨b, hb, ?_⟩
    intro x
    exact markedLengthSpectrum_collar_product R hg hR hGeom a b hpos
      ((nativeFrickeHomeomorph hA hAlt).symm x)

end LowDimensionalTopology.Geometry.Teichmuller
