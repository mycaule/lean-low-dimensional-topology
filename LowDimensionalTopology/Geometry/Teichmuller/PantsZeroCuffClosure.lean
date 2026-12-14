module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostRemainder
public import LowDimensionalTopology.Geometry.Teichmuller.PantsPureTwistIntersectionClosure

/-! Closedness of the actual extended cost graph recognizes all zero-cuff
limits of one positive pants domain as pure real twist spectra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter

namespace LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
open Surfaces Surfaces.HandlePresentation

theorem exists_pure_twist_of_mem_closure_range
    {X J : Type} [TopologicalSpace X] [Fintype J]
    {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
    {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)
    (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ B : ℝ, IsCompact {x : D | ∑ b ∈ F, (x.val b : ℝ) ≤ B})
    (f : NonnegativeSpectrum X)
    (hf : f ∈ closure (range (fun x => Q.spectrum (pantsVector x))))
    (hzero : ∀ j, (f (a j) : ℝ) = 0) :
    ∃ v : J → ℝ, Q.spectrum (0, v) = f := by
  let g (u : NonnegativeSpectrum X) := ((fun j => (u (a j) : ℝ)), u)
  have hg : Continuous g := by unfold g; fun_prop
  have hc : IsClosed (range Q.extendedGraph) := (Q.extendedGraph_proper F hF).isClosedMap.isClosed_range
  have hsub : range (fun x => Q.spectrum (pantsVector x)) ⊆ g ⁻¹' range Q.extendedGraph := by
    rintro u ⟨x, rfl⟩
    refine ⟨pantsVector x, ?_⟩
    apply Prod.ext
    · funext j
      exact (Q.spectrum_cuff x j).symm
    · rfl
  have hmem : g f ∈ range Q.extendedGraph := closure_minimal hsub (hc.preimage hg) hf
  obtain ⟨⟨l, v⟩, he⟩ := hmem
  have hl : l = 0 := (congrArg Prod.fst he).trans (funext hzero)
  exact ⟨v, hl ▸ congrArg Prod.snd he⟩

theorem exists_pure_twist_of_mem_closure_native_range
    {X J : Type} [TopologicalSpace X] [Fintype J]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {a : J → EssentialSimpleFreeClass X}
    {H : nativeNonnegativeLengthImage R hg hgenus hA hAlt ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate _ a H)
    (f : NonnegativeSpectrum X)
    (hf : f ∈ closure (range (fun x => Q.spectrum (pantsVector x))))
    (hzero : ∀ j, (f (a j) : ℝ) = 0) :
    ∃ v : J → ℝ, Q.spectrum (0, v) = f := by
  obtain ⟨F, hF⟩ := compact_sublevels_of_native_length_image R hg hgenus hA hAlt
  exact Q.exists_pure_twist_of_mem_closure_range F hF f hf hzero

theorem zero_cuff_closure_range_mem_weightedIntersectionClosure
    {X J : Type} [TopologicalSpace X] [Fintype J] [Nonempty J]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)
    {a : J → EssentialSimpleFreeClass X}
    {H : nativeNonnegativeLengthImage R hg hgenus hA hAlt ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate _ a H)
    (hshift : ∀ k : J → ℤ, ∃ e : X ≃ₜ X, ∀ x b,
      (H.symm (shiftPants k x)).val b = (H.symm x).val (essentialSimpleFreeClassEquiv e b))
    (f : NonnegativeSpectrum X)
    (hf : f ∈ closure (range (fun x => Q.spectrum (pantsVector x))))
    (hzero : ∀ j, (f (a j) : ℝ) = 0) :
    f ∈ closure (range (fun p : Ioi (0 : ℝ) × EssentialSimpleFreeClass X =>
      (weightedIntersectionSpectrum R hg hgenus hGeom p).val)) := by
  obtain ⟨v, rfl⟩ := Q.exists_pure_twist_of_mem_closure_native_range R hg hgenus hA hAlt f hf hzero
  exact Q.pure_twist_spectrum_mem_weightedIntersectionClosure R hg hgenus hA hAlt hGeom hshift v

end LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
