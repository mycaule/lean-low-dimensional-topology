/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockExistence
public import LowDimensionalTopology.Geometry.Surfaces.PositiveSpectrumProjectiveEmbedding
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeMarkedLengthSpectrumContinuity
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrum
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectra

/-! The exact original projective marked-length embedding follows from
the registered finite actual-length embedding and actual four-class trace
recurrences. The geometric recurrence premise is explicit and separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

/-- Transfer actual trace recurrences to the complete original projective
marked-length spectrum, retaining its original native Fricke domain. -/
theorem nativeProjectiveMarkedLengthEmbedding_of_coshRecurrences
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) (Nat.lt_of_succ_le hg) e m))
    (hrec : PositiveSpectrumCoshRecurrences (frickeMarkedLengthSpectrum R hg hgenus hA)) :
    Topology.IsEmbedding
      (fun t : nativeFrickeImage hA =>
        projectivizePositiveSpectrum (frickeMarkedLengthSpectrum R hg hgenus hA t)) := by
  obtain ⟨C, hCE, hCP⟩ := (nativeFiniteLengthEmbedding_proved R hg hgenus hA)
  let j : Fin (9 * g - 9) := ⟨0, by omega⟩
  have hE := (frickeMarkedLengthSpectrum_properEmbedding_of_finiteEvaluation R
    (Nat.lt_of_succ_le hg) hgenus hA C hCE hCP).1
  exact isEmbedding_projectivizePositiveSpectrum_of_coshRecurrences (C j)
    (frickeMarkedLengthSpectrum R hg hgenus hA) hE hrec

end LowDimensionalTopology.Geometry.Teichmuller
