module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsPureTwistIntersectionClosure

/-! Every nonzero pure twist has a nonzero actual cost spectrum and lies
in the original weighted-intersection cone with the zero spectrum removed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
open Surfaces Surfaces.HandlePresentation

variable {X J : Type} [TopologicalSpace X] [Fintype J]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {a : J → EssentialSimpleFreeClass X}
    {H : nativeNonnegativeLengthImage R hg hgenus hA hAlt ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate _ a H)

theorem pure_twist_spectrum_ne_zero_of_ne_zero (v : J → ℝ) (hv : v ≠ 0) :
    Q.spectrum (0, v) ≠ 0 := by
  obtain ⟨F, hF⟩ := compact_sublevels_of_native_length_image R hg hgenus hA hAlt
  have hp := Q.pure_twist_pos F hF v hv
  intro he
  have hz (b : EssentialSimpleFreeClass X) : Q.q b (0, v) = 0 :=
    congrArg (fun u : NonnegativeSpectrum X => (u b : ℝ)) he
  have hcost : Q.totalCost F (0, v) = 0 := by
    unfold totalCost
    exact Finset.sum_eq_zero fun b _hb => hz b
  exact (ne_of_gt hp) hcost

theorem pure_twist_spectrum_mem_nonzeroWeightedIntersectionClosure [Nonempty J]
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)
    (hshift : ∀ k : J → ℤ, ∃ e : X ≃ₜ X, ∀ x b,
      (H.symm (shiftPants k x)).val b = (H.symm x).val (essentialSimpleFreeClassEquiv e b))
    (v : J → ℝ) (hv : v ≠ 0) :
    Q.spectrum (0, v) ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hgenus hGeom := by
  refine ⟨Q.pure_twist_spectrum_mem_weightedIntersectionClosure R hg hgenus hA hAlt hGeom hshift v, ?_⟩
  simpa only [mem_singleton_iff] using Q.pure_twist_spectrum_ne_zero_of_ne_zero R hg hgenus hA hAlt v hv

end LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
