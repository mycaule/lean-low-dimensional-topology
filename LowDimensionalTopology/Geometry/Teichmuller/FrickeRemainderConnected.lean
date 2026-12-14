/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.EuclideanCompactificationBoundary
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeProjectiveOpenBall
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedIntersectionClosureProof

/-! Connectedness of the entire added boundary in the full projective length space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom

/-- The new points form a compact subset of the *ambient* projective space. -/
theorem isCompact_fricke_remainder (a₀ : A₀) :
    IsCompact (C₀ a₀ \ range (I₀ a₀)) := by
  let C := C₀ a₀
  let I := range (I₀ a₀)
  let : CompactSpace C := isCompact_iff_compactSpace.mp
    (isCompact_frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt a₀)
  have he : (C \ I) = (Subtype.val : C → P₀) '' ((Subtype.val : C → P₀) ⁻¹' I)ᶜ := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      exact ⟨⟨y,hy⟩, hn, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
  rw [he]
  exact (isOpen_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀
    ).isClosed_compl.isCompact.image continuous_subtype_val

/-- The entire projective remainder is preconnected, even before identifying
which spectra occur there. This uses the dimension of the Fricke interior. -/
theorem isPreconnected_fricke_remainder (a₀ : A₀) :
    IsPreconnected (C₀ a₀ \ range (I₀ a₀)) := by
  let E := EuclideanSpace ℝ (Fin (6 * g - 6))
  obtain ⟨e⟩ := frickeProjectiveMarkedLengthSpectrum_open_ball R hg hgenus hA hAlt a₀
  let H : E ≃ₜ range (I₀ a₀) := Homeomorph.unitBall.trans e.symm
  let f : E → P₀ := Subtype.val ∘ H
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp H.isEmbedding
  have him : range f = range (I₀ a₀) := by
    rw [show f = Subtype.val ∘ H from rfl, range_comp, H.surjective.range_eq, image_univ,
      Subtype.range_val]
  have hrank : 1 < Module.rank ℝ E := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp only [E, finrank_euclideanSpace_fin]
    omega
  have hk := isCompact_fricke_remainder R hg hgenus hA hAlt a₀
  have hc := isCompact_frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt a₀
  unfold frickeMarkedLengthSpectrumProjectiveClosure at hk hc ⊢
  rw [← him] at hk hc ⊢
  exact isPreconnected_compactification_remainder hrank hf hc hk

end LowDimensionalTopology.Geometry.Teichmuller
