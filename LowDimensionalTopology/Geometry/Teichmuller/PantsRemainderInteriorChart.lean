/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsRayConeCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsProjectiveInteriorChart

/-! Interior of the collar on the actual remainder of the Fricke image. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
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
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
local notation "K₀" => (fun a₀ => C₀ a₀ \ range (I₀ a₀))


local notation "N₀" => NonnegativeSpectrum X
local notation "D₀" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "Y₀" => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


variable {κ : Type*} [Fintype κ] [Nonempty κ] (L : κ → EssentialSimpleCircle X) (a₀ : EssentialSimpleFreeClass X)
local notation "U₁" => positivePantsRayCone L (K₀ a₀)
set_option quotPrecheck false in
local notation "W₁" =>
  ((K₀ a₀) ∩ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass))
local notation "D₁" => nativePantsThickProjectiveDomain R hg hgenus hA hAlt L a₀
local notation "T₁" => nativePantsThickFrickeDomain R hg hgenus hA hAlt L

def actualPantsInteriorChart (q : D₀ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ)) :
    D₁ ≃ₜ (↥W₁ × Ioo (0 : ℝ) 1) :=
  (nativePantsProjectiveLengthRestriction R hg hgenus hA hAlt L a₀).trans
    ((pantsChartRestriction L q hq 1).trans (positivePantsMinCoordinates L (K₀ a₀)))

/-- The first interior coordinate is the actual projective image under the
same original pants spectrum chart. -/
theorem actualPantsInteriorChart_fst_image
    (q : D₀ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (t : nativeFrickeImage hA)
    (ht : t ∈ nativePantsThickFrickeDomain R hg hgenus hA hAlt L) :
    (actualPantsInteriorChart R hg hgenus hA hAlt L a₀ q hq
      ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀ t, ⟨t, ht, rfl⟩⟩).1.val =
        projectivizeNonnegativeSpectrum
          ⟨(q (nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt t)).val,
            positivePantsRayCone_nonzero L (K₀ a₀) (q (Y₀ t))⟩ := by
  change (positivePantsMinCoordinates L (K₀ a₀)
    (pantsChartRestriction L q hq 1
      (nativePantsProjectiveLengthRestriction R hg hgenus hA hAlt L a₀
        ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀ t, ⟨t, ht, rfl⟩⟩))).1.val = _
  rw [nativePantsProjectiveLengthRestriction_apply_image R hg hgenus hA hAlt L a₀ t ht]
  rfl

/-- The second interior coordinate is exactly the reciprocal minimum of the
original unscaled pants lengths, because the same chart preserves them all. -/
theorem actualPantsInteriorChart_snd_image
    (q : D₀ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (t : nativeFrickeImage hA)
    (ht : t ∈ nativePantsThickFrickeDomain R hg hgenus hA hAlt L) :
    (actualPantsInteriorChart R hg hgenus hA hAlt L a₀ q hq
      ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀ t, ⟨t, ht, rfl⟩⟩).2.val =
        (testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass)
          (positiveSpectrumToNonnegative (frickeMarkedLengthSpectrum R hg hgenus hA hAlt t)))⁻¹ := by
  change (positivePantsMinCoordinates L (K₀ a₀)
    (pantsChartRestriction L q hq 1
      (nativePantsProjectiveLengthRestriction R hg hgenus hA hAlt L a₀
        ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀ t, ⟨t, ht, rfl⟩⟩))).2.val = _
  rw [nativePantsProjectiveLengthRestriction_apply_image R hg hgenus hA hAlt L a₀ t ht]
  change (testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass)
      (q (Y₀ t)).val)⁻¹ = _
  congr 1
  apply congrArg (Finset.univ.inf' Finset.univ_nonempty)
  funext j
  exact hq _ j


end LowDimensionalTopology.Geometry.Teichmuller
