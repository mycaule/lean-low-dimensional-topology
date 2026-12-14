module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsZeroCuffClosure

/-! A genuine rescaled length limit with uniformly positive unscaled
cuffs and zero limiting cuff values is a pure twist cost spectrum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter

namespace LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
open Surfaces Surfaces.HandlePresentation

set_option backward.isDefEq.respectTransparency false in
theorem exists_pure_twist_of_scaled_length_limit
    {ι : Type*} {l : Filter ι} [NeBot l]
    {X J : Type} [TopologicalSpace X] [Fintype J]
    {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
    {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)
    (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ B : ℝ, IsCompact {x : D | ∑ b ∈ F, (x.val b : ℝ) ≤ B})
    (x : ι → (J → Ioi (0 : ℝ)) × (J → ℝ)) (r : ι → Ioi (0 : ℝ))
    (hr : Tendsto (fun i => (r i).val) l (𝓝 (0 : ℝ)))
    (δ : ℝ) (hδ : 0 < δ)
    (hthick : ∀ᶠ i in l, ∀ j, δ ≤ ((x i).1 j).val)
    (f : NonnegativeSpectrum X)
    (hlim : ∀ b, Tendsto (fun i => (r i).val * ((H.symm (x i)).val b : ℝ)) l (𝓝 (f b : ℝ)))
    (hzero : ∀ j, (f (a j) : ℝ) = 0) :
    ∃ v : J → ℝ, Q.spectrum (0, v) = f := by
  let z (i : ι) := (r i).val • pantsVector (x i)
  have hq (b : EssentialSimpleFreeClass X) :
      Tendsto (fun i => Q.q b (z i)) l (𝓝 (f b : ℝ)) := by
    have hsmul (i : ι) : Q.q b (z i) = (r i).val * Q.q b (pantsVector (x i)) :=
      (Q.cost b).smul _ (r i).property.le _
    simp only [hsmul]
    obtain ⟨C, hC⟩ := Q.bound (δ / 2) (half_pos hδ) b
    apply tendsto_of_scale_additive_bounds (C := C) hr (fun i => (r i).property) (hlim b)
    filter_upwards [hthick] with i hi
    exact hC (x i) (fun j => (half_lt_self hδ).trans_le (hi j))
  have hspectrum : Tendsto (fun i => Q.spectrum (z i)) l (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro b
    exact tendsto_subtype_rng.mpr (hq b)
  have hfirst : Tendsto (fun i => (z i).1) l (𝓝 (0 : J → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun i => (r i).val * ((x i).1 j).val) l (𝓝 (0 : ℝ))
    simpa only [Q.cuff, hzero] using hlim (a j)
  have hgraph : Tendsto (fun i => Q.extendedGraph (z i)) l (𝓝 ((0 : J → ℝ), f)) :=
    hfirst.prodMk_nhds hspectrum
  have hc : IsClosed (range Q.extendedGraph) := (Q.extendedGraph_proper F hF).isClosedMap.isClosed_range
  obtain ⟨⟨u, v⟩, he⟩ := hc.mem_of_tendsto hgraph (Eventually.of_forall fun i => mem_range_self (z i))
  have hu : u = 0 := congrArg Prod.fst he
  exact ⟨v, hu ▸ congrArg Prod.snd he⟩

theorem exists_pure_twist_of_native_scaled_length_limit
    {ι : Type*} {l : Filter ι} [NeBot l]
    {X J : Type} [TopologicalSpace X] [Fintype J]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {a : J → EssentialSimpleFreeClass X}
    {H : nativeNonnegativeLengthImage R hg hgenus hA hAlt ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate _ a H)
    (x : ι → (J → Ioi (0 : ℝ)) × (J → ℝ)) (r : ι → Ioi (0 : ℝ))
    (hr : Tendsto (fun i => (r i).val) l (𝓝 (0 : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hthick : ∀ᶠ i in l, ∀ j, δ ≤ ((x i).1 j).val)
    (f : NonnegativeSpectrum X)
    (hlim : ∀ b, Tendsto (fun i => (r i).val * ((H.symm (x i)).val b : ℝ)) l (𝓝 (f b : ℝ)))
    (hzero : ∀ j, (f (a j) : ℝ) = 0) :
    ∃ v : J → ℝ, Q.spectrum (0, v) = f := by
  obtain ⟨F, hF⟩ := compact_sublevels_of_native_length_image R hg hgenus hA hAlt
  exact Q.exists_pure_twist_of_scaled_length_limit F hF x r hr δ hδ hthick f hlim hzero

theorem native_scaled_length_limit_mem_weightedIntersectionClosure
    {ι : Type*} {l : Filter ι} [NeBot l]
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
    (x : ι → (J → Ioi (0 : ℝ)) × (J → ℝ)) (r : ι → Ioi (0 : ℝ))
    (hr : Tendsto (fun i => (r i).val) l (𝓝 (0 : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hthick : ∀ᶠ i in l, ∀ j, δ ≤ ((x i).1 j).val)
    (f : NonnegativeSpectrum X)
    (hlim : ∀ b, Tendsto (fun i => (r i).val * ((H.symm (x i)).val b : ℝ)) l (𝓝 (f b : ℝ)))
    (hzero : ∀ j, (f (a j) : ℝ) = 0) :
    f ∈ closure (range (fun p : Ioi (0 : ℝ) × EssentialSimpleFreeClass X =>
      (weightedIntersectionSpectrum R hg hgenus hGeom p).val)) := by
  obtain ⟨v, rfl⟩ := Q.exists_pure_twist_of_native_scaled_length_limit R hg hgenus hA hAlt
    x r hr δ hδ hthick f hlim hzero
  exact Q.pure_twist_spectrum_mem_weightedIntersectionClosure R hg hgenus hA hAlt hGeom hshift v

end LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
