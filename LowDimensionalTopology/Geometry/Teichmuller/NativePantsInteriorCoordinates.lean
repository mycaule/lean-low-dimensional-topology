/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Unproved.Teichmuller.NativePantsIntersectionChart
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeProjectiveOpenBall
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Exact restrictions of a pants spectrum chart and recovery of its original length representative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- A prescribed pants-coordinate lower bound inside the original spectrum subset. -/
def pantsSpectrumThickPart {X : Type} [TopologicalSpace X] {ι : Type*}
    (D : Set (NonnegativeSpectrum X)) (L : ι → EssentialSimpleCircle X) (r : ℝ) : Set D :=
  {x | ∀ j, r < (x.val (L j).freeClass : ℝ)}

/-- Any actual pants-coordinate-preserving chart restricts to a homeomorphism
at every common strict coordinate lower bound. -/
def pantsChartRestriction {X : Type} [TopologicalSpace X] {ι : Type*}
    {D U : Set (NonnegativeSpectrum X)} (L : ι → EssentialSimpleCircle X)
    (q : D ≃ₜ U)
    (hq : ∀ (x : D) (j : ι), ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (r : ℝ) : pantsSpectrumThickPart D L r ≃ₜ pantsSpectrumThickPart U L r :=
  q.subtype (fun x => by
    change (∀ j, r < (x.val (L j).freeClass : ℝ)) ↔
      ∀ j, r < ((q x).val (L j).freeClass : ℝ)
    simp only [hq])

@[simp] theorem pantsChartRestriction_apply_val
    {X : Type} [TopologicalSpace X] {ι : Type*} {D U : Set (NonnegativeSpectrum X)}
    (L : ι → EssentialSimpleCircle X) (q : D ≃ₜ U)
    (hq : ∀ (x : D) (j : ι), ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (r : ℝ) (x : pantsSpectrumThickPart D L r) :
    (pantsChartRestriction L q hq r x).val = q x.val := rfl

@[simp] theorem pantsChartRestriction_symm_apply_val
    {X : Type} [TopologicalSpace X] {ι : Type*} {D U : Set (NonnegativeSpectrum X)}
    (L : ι → EssentialSimpleCircle X) (q : D ≃ₜ U)
    (hq : ∀ (x : D) (j : ι), ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (r : ℝ) (x : pantsSpectrumThickPart U L r) :
    ((pantsChartRestriction L q hq r).symm x).val = q.symm x.val := rfl

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

/-- The unchanged whole marked-length image, regarded in the nonnegative spectrum product. -/
def nativeNonnegativeLengthImage : Set (NonnegativeSpectrum X) :=
  range (fun t : nativeFrickeImage hA => positiveSpectrumToNonnegative
    (frickeMarkedLengthSpectrum R hg hgenus hA hAlt t))

/-- Every actual native Fricke coordinate vector has its full original
length spectrum, and the original product topology is retained exactly. -/
def nativeNonnegativeLengthHomeomorph :
    nativeFrickeImage hA ≃ₜ nativeNonnegativeLengthImage R hg hgenus hA hAlt :=
  (isEmbedding_positiveSpectrumToNonnegative.comp
    (frickeMarkedLengthSpectrum_properEmbedding_proved R hg hgenus hA hAlt).1).toHomeomorph

@[simp] theorem nativeNonnegativeLengthHomeomorph_apply_val (t : nativeFrickeImage hA) :
    (nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt t).val =
      positiveSpectrumToNonnegative (frickeMarkedLengthSpectrum R hg hgenus hA hAlt t) := rfl

/-- An actual projective Fricke spectrum determines its unique original
unscaled length spectrum through the proved projective embedding. -/
def projectiveFrickeToLengthHomeomorph (a₀ : EssentialSimpleFreeClass X) :
    range (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀) ≃ₜ
      nativeNonnegativeLengthImage R hg hgenus hA hAlt :=
  (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀).toHomeomorph.symm.trans
    (nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt)

@[simp] theorem projectiveFrickeToLengthHomeomorph_apply_image
    (a₀ : EssentialSimpleFreeClass X) (t : nativeFrickeImage hA) :
    (projectiveFrickeToLengthHomeomorph R hg hgenus hA hAlt a₀
      ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀ t, mem_range_self _⟩).val =
        positiveSpectrumToNonnegative (frickeMarkedLengthSpectrum R hg hgenus hA hAlt t) := by
  change ((nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt)
    ((isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀).toHomeomorph.symm
      ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀ t, mem_range_self _⟩)).val = _
  rw [IsEmbedding.toHomeomorph_symm_apply]
  rfl

@[simp] theorem projectiveFrickeToLengthHomeomorph_symm_apply_image
    (a₀ : EssentialSimpleFreeClass X) (t : nativeFrickeImage hA) :
    ((projectiveFrickeToLengthHomeomorph R hg hgenus hA hAlt a₀).symm
      ⟨positiveSpectrumToNonnegative (frickeMarkedLengthSpectrum R hg hgenus hA hAlt t),
        mem_range_self _⟩).val = frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀ t := by
  change frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀
    ((nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt).symm
      ⟨positiveSpectrumToNonnegative (frickeMarkedLengthSpectrum R hg hgenus hA hAlt t),
        mem_range_self _⟩) = _
  exact congrArg (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀)
    ((nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt).symm_apply_apply t)

end LowDimensionalTopology.Geometry.Teichmuller
