module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsZeroCuffClosure

/-! Zero-cuff points in the closure of one actual positive remainder
domain are pure twist spectra in the original weighted-intersection closure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
open Surfaces Surfaces.HandlePresentation

variable {X J : Type} [TopologicalSpace X] [Fintype J] [Nonempty J]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {a : J → EssentialSimpleFreeClass X}
    {H : nativeNonnegativeLengthImage R hg hgenus hA hAlt ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate _ a H)

local notation "N₀" => NonnegativeSpectrum X
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "K₀" => (fun a₀ => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt a₀ \
  range (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀))

theorem exists_pure_twist_of_mem_closure_positive_remainder
    (a₀ : EssentialSimpleFreeClass X) (f : N₀)
    (hf : f ∈ closure {u : N₀ | (∃ w : V₀, w.val = u ∧ projectivizeNonnegativeSpectrum w ∈ K₀ a₀) ∧
      ∀ j, 0 < (u (a j) : ℝ)})
    (hzero : ∀ j, (f (a j) : ℝ) = 0) : ∃ v : J → ℝ, Q.spectrum (0, v) = f := by
  rw [← Q.range_eq_positive_remainder R hg hgenus hA hAlt a₀] at hf
  exact Q.exists_pure_twist_of_mem_closure_native_range R hg hgenus hA hAlt f hf hzero

include Q in
theorem zero_cuff_closure_positive_remainder_mem_weightedIntersectionClosure
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)
    (hshift : ∀ k : J → ℤ, ∃ e : X ≃ₜ X, ∀ x b,
      (H.symm (shiftPants k x)).val b = (H.symm x).val (essentialSimpleFreeClassEquiv e b))
    (a₀ : EssentialSimpleFreeClass X) (f : N₀)
    (hf : f ∈ closure {u : N₀ | (∃ w : V₀, w.val = u ∧ projectivizeNonnegativeSpectrum w ∈ K₀ a₀) ∧
      ∀ j, 0 < (u (a j) : ℝ)})
    (hzero : ∀ j, (f (a j) : ℝ) = 0) :
    f ∈ closure (range (fun p : Ioi (0 : ℝ) × EssentialSimpleFreeClass X =>
      (weightedIntersectionSpectrum R hg hgenus hGeom p).val)) := by
  obtain ⟨v, rfl⟩ := Q.exists_pure_twist_of_mem_closure_positive_remainder R hg hgenus hA hAlt
    a₀ f hf hzero
  exact Q.pure_twist_spectrum_mem_weightedIntersectionClosure R hg hgenus hA hAlt hGeom hshift v

end LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
