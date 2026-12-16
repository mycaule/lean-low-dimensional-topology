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
    (hA : ∀ m, Nonempty (Geometry.Teichmuller.NormalizedCanonicalFuchsianModel (R := R) (Nat.lt_of_succ_le hg) e m))
    (F : Finset (EssentialSimpleFreeClass X))
    (hfill : ∀ a, ∃ b ∈ F, 0 < geometricIntersectionNumber R hg hR a b)
    (B : ℝ) :
    IsCompact {x : nativeFrickeImage hA |
      ∑ a ∈ F, (frickeMarkedLengthSpectrum R hg hR hA x a : ℝ) ≤ B} := by
  let := nativeFrickeTopology hA
  let L := frickeMarkedLengthSpectrum R hg hR hA
  have hproper : IsProperMap L :=
    (frickeMarkedLengthSpectrum_properEmbedding_proved R hg hR hA).2
  apply isCompact_filling_positive_spectrum_sublevel L hproper F _ _ B
  · intro a
    refine ⟨2 * ((∑ b ∈ F, (geometricIntersectionNumber R hg hR a b : ℝ)) + 1),
      by positivity, ?_⟩
    intro x
    change (markedLengthSpectrum R hg hR ((nativeFrickeHomeomorph hA).symm x) a : ℝ) ≤ _
    exact markedLengthSpectrum_le_filling_sum_of_geometric_bound R hg hR
      F hfill a
      ((nativeFrickeHomeomorph hA).symm x)
  · intro a
    obtain ⟨b, hb, hpos⟩ := hfill a
    refine ⟨b, hb, ?_⟩
    intro x
    exact markedLengthSpectrum_collar_product R hg hR a b hpos
      ((nativeFrickeHomeomorph hA).symm x)

end LowDimensionalTopology.Geometry.Teichmuller
