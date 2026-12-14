/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeCanonicalCoshRecurrences
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalPolygonSimpleWordCircles
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockExistence
public import LowDimensionalTopology.Geometry.Teichmuller.NativeProjectiveMarkedLengthOfRecurrences

/-! The complete original positive marked-length spectrum remains an
embedding after quotienting by one common positive scale. Actual simple
polygon circles supply nondegenerate canonical trace recurrences; their
unique continuous positive scale recovers the entire original spectrum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

/-- Four fixed actual original simple classes give the canonical trace
recurrence on the whole unchanged native Fricke image. -/
theorem frickeMarkedLengthSpectrum_coshRecurrences_proved :
    PositiveSpectrumCoshRecurrences (frickeMarkedLengthSpectrum R hg hgenus hA hAlt) := by
  obtain ⟨cA, cB, cAB, cABinv, hCA, hCB, hCAB, hCABinv⟩ :=
    exists_finalHandle_simple_word_circles (Nat.lt_of_succ_le hg)
  exact frickeMarkedLengthSpectrum_coshRecurrences_of_polygon_circles R
    (Nat.lt_of_succ_le hg) hgenus hA hAlt cA cB cAB cABinv hCA hCB hCAB hCABinv

/-- The exact full original projective marked-length embedding theorem,
with only its original surface, marking and normalized-model inputs. -/
theorem nativeProjectiveMarkedLengthEmbedding_proved :
    Unproved.Teichmuller.NativeProjectiveMarkedLengthEmbedding R hg hgenus hA hAlt :=
  nativeProjectiveMarkedLengthEmbedding_of_coshRecurrences R hg hgenus hA hAlt
    (nativeFiniteLengthEmbedding_proved R hg hgenus hA hAlt)
    (frickeMarkedLengthSpectrum_coshRecurrences_proved R hg hgenus hA hAlt)

end LowDimensionalTopology.Geometry.Teichmuller
