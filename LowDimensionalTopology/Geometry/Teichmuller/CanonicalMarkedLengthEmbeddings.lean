/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalOrientedCanonicalCutExistence
public import LowDimensionalTopology.Geometry.Teichmuller.NativeProjectiveMarkedLengthEmbeddingProof

/-! The length embeddings directly in the full-log quasiconformal
metric. Only the closed surface and its genus are given. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation


variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)

/-- Simultaneous embeddings on the original marked quotient, with every
auxiliary cut, Fuchsian model and transverse choice constructed. -/
theorem markedLengthSpectrum_embeddings :
    let m := TeichmullerSpace.qcMetricSpace R (Nat.lt_of_succ_le hg) hgenus
    letI : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let L := markedLengthSpectrum R hg hgenus
    (∃ classes : Fin (9 * g - 9) → EssentialSimpleFreeClass X,
      let f := fun t i => L t (classes i)
      IsEmbedding f ∧ IsProperMap f) ∧
    (IsEmbedding L ∧ IsProperMap L) ∧
    IsEmbedding (projectivizePositiveSpectrum ∘ L) := by
  let m := TeichmullerSpace.qcMetricSpace R (Nat.lt_of_succ_le hg) hgenus
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨p, ⟨D⟩⟩ := R.exists_originalOrientedCanonicalCut (by omega : 0 < g) hgenus
  let hA := canonicalNormalizedModelsAvailable_of_originalOrientedCut (Nat.lt_of_succ_le hg) D
  let hAlt := fun m => (chosenCanonicalModel hA m).canonicalLastPairAxisAlternation
  let e : TeichmullerSpace.{0, 0} R ≃ₜ nativeFrickeImage hA :=
    (finiteFrickeCoordinates_openEmbedding_of_originalOrientedCut R (Nat.lt_of_succ_le hg) D
      hgenus).isEmbedding.toHomeomorph
  let F := frickeMarkedLengthSpectrum R hg hgenus hA hAlt
  have he : markedLengthSpectrum R hg hgenus = F ∘ e := by
    funext t
    let := nativeFrickeTopology hA
    let H := nativeFrickeHomeomorph hA hAlt
    exact congrArg (markedLengthSpectrum R hg hgenus) (H.symm_apply_apply t).symm
  dsimp only
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc, hp⟩ := nativeFiniteLengthEmbedding_proved R hg hgenus hA hAlt
    exact ⟨c, hc.comp e.isEmbedding, hp.comp e.isProperMap⟩
  · obtain ⟨hf, hp⟩ := frickeMarkedLengthSpectrum_properEmbedding_proved R hg hgenus hA hAlt
    exact ⟨hf.comp e.isEmbedding, hp.comp e.isProperMap⟩
  · have hproj : IsEmbedding (projectivizePositiveSpectrum ∘ F) :=
      nativeProjectiveMarkedLengthEmbedding_proved R hg hgenus hA hAlt
    exact hproj.comp e.isEmbedding


end LowDimensionalTopology.Geometry.Teichmuller
