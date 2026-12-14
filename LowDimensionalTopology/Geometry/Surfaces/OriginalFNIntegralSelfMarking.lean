module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnSelfMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullTurnSelfTransport
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedSpectrumReindexing

/-! A full original angular turn supplies one fixed actual positive smooth
mapping class, acting by a signed full-angle translation everywhere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian AngularTwist

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-reference-change action is the literal smooth
precomposition action on the unchanged original marked quotient. -/
theorem originalFNSelfMarkingAction_eq_precompose
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph)
    (q : TeichmullerSpace.{0, 0} R) :
    originalFNSelfMarkingAction R hg hR f hf q = TeichmullerSpace.precompose f hf q := by
  refine Quotient.inductionOn q ?_
  intro m
  change originalFNSelfMarkingAction R hg hR f hf (TeichmullerSpace.mk m) =
    TeichmullerSpace.precompose f hf (TeichmullerSpace.mk m)
  rw [originalFNSelfMarkingAction_mk]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The whole original spectrum, rather than only one transverse length,
transforms by the fixed actual source free-class permutation. -/
theorem markedLengthSpectrum_originalFNSelfMarkingAction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph)
    (q : TeichmullerSpace.{0, 0} R) (b : EssentialSimpleFreeClass X) :
    markedLengthSpectrum R hg hR (originalFNSelfMarkingAction R (Nat.lt_of_succ_le hg) hR f hf q) b =
      markedLengthSpectrum R hg hR q (essentialSimpleFreeClassEquiv f.toHomeomorph b) := by
  rw [originalFNSelfMarkingAction_eq_precompose]
  exact markedLengthSpectrum_precompose R hg hR f hf q b

set_option backward.isDefEq.respectTransparency false in
/-- For every cuff, a fixed positive smooth self marking realizes one
signed full real turn on every marked point, preserving all cuff lengths. -/
theorem OriginalFNRealization.exists_signed_integral_self_marking
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m), ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (j : Fin (3 * g - 3)) :
    ∃ (f : OrientedSurfaceAut R) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      letI := nativeFrickeTopology hA
      ∀ q : TeichmullerSpace.{0, 0} R,
        (originalFNRealCoordinateMap R hg hR hA hAlt D₀ Θ
          (nativeFrickeHomeomorph hA hAlt
            (originalFNSelfMarkingAction R hg hR f.smooth f.orientation_preserving q))).1 =
          (originalFNRealCoordinateMap R hg hR hA hAlt D₀ Θ (nativeFrickeHomeomorph hA hAlt q)).1 ∧
        ∀ k, Θ (nativeFrickeHomeomorph hA hAlt
          (originalFNSelfMarkingAction R hg hR f.smooth f.orientation_preserving q)) k =
            Θ (nativeFrickeHomeomorph hA hAlt q) k + (if k = j then ε * (2 * Real.pi) else 0) := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hAne, htA⟩ := (D₀.cuff j).exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hAne).mpr htA)
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hfib := originalCuff_normalized_canonical_fibers (D₀.cuff j) (D₀.simple j)
    hp A Q s hs hAΓ hcov hQA
  obtain ⟨E, he, ho, hE⟩ := exists_full_period_annulus pQ s hs hpQ.1.continuous
    hpQ.1.isLocalHomeomorph.isOpenMap hfib
  let C := dehnAmbientHomeomorph E he ho
  have hcollar := full_period_annulus_collar pQ s hs E he ho hE hfib
  have hoff := full_period_annulus_off pQ s hs E he ho hE
  obtain ⟨f, hf, hhom, ε, hε, hbase⟩ := originalFN_smooth_marking_turn_coordinates
    R hg hR hA hAlt D₀ φ Θ hφ hΘ j hp A Q s hs hAΓ hcov hQA C hcollar hoff
  obtain ⟨tf⟩ := originalFNMarkedTransport_of_fullTurn D₀ j hp A Q s hs hAΓ hcov hQA
    C hcollar hoff f hf hhom
  exact ⟨⟨f, hf⟩, ε, hε, originalFNSelfMarkingAction_global_coordinates
    R hg hR hA hAlt D₀ φ Θ hφ hΘ f hf tf (fun k => if k = j then ε * (2 * Real.pi) else 0) hbase⟩

end LowDimensionalTopology.Geometry.Teichmuller
