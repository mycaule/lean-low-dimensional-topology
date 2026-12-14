module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNonCuffPeriod
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedFillingLengthTransport
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassAction

/-! A literal Fricke point has an actual ordered FN target. Non-cuff
classes and every corresponding complete BV length retain their meaning. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

theorem OriginalFNMarkedTransport.cuffFreeClasses_image
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}
    (t : OriginalFNMarkedTransport D₀ m D) :
    essentialSimpleFreeClassEquiv t.map '' D₀.cuffFreeClasses = D.cuffFreeClasses := by
  ext a
  constructor
  · rintro ⟨b, ⟨j, c, hc, hcb⟩, rfl⟩
    refine ⟨j, c.mapHomeomorph t.map, ?_, ?_⟩
    · change range (t.map ∘ c.val) = _
      rw [range_comp, hc, t.map_image_cuff]
    · change essentialSimpleFreeClassEquiv t.map c.freeClass = _
      rw [hcb]
  · rintro ⟨j, c, hc, hca⟩
    let b := c.mapHomeomorph t.map.symm
    have hb : range b.val = range (D₀.cuff j).curve := by
      change range (t.map.symm ∘ c.val) = _
      rw [range_comp, hc, ← t.map_image_cuff j, image_image]
      simp only [t.map.symm_apply_apply, image_id']
    refine ⟨b.freeClass, ⟨j, b, hb, rfl⟩, ?_⟩
    change essentialSimpleFreeClassEquiv t.map
      ((essentialSimpleFreeClassEquiv t.map).symm c.freeClass) = a
    rw [Equiv.apply_symm_apply, hca]

set_option backward.isDefEq.respectTransparency false in
theorem exists_originalFNPantsFrickeRealization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (htrace : ∀ j, range (L j).val = range (D.cuff j).curve)
    (b : EssentialSimpleFreeClass X) (hb : b ∉ range (fun j => (L j).freeClass))
    (x : nativeFrickeImage hA) :
    ∃ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D' : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D m D')
      (b' : EssentialSimpleFreeClass m.carrier),
      x = ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m), ⟨TeichmullerSpace.mk m, rfl⟩⟩ ∧
        b' = essentialSimpleFreeClassEquiv m.marking.toHomeomorph b ∧ b' ∉ D'.cuffFreeClasses ∧
        (∀ P : OriginalFNNonCuffPeriodData D' b', P.geodesic.length.toReal =
          (frickeMarkedLengthSpectrum R hg hgenus hA hAlt x b : ℝ)) ∧
        ∀ j, (D'.cuff j).length.toReal =
          (frickeMarkedLengthSpectrum R hg hgenus hA hAlt x (L j).freeClass : ℝ) := by
  classical
  let := nativeFrickeTopology hA
  let H := nativeFrickeHomeomorph hA hAlt
  obtain ⟨m, hm⟩ := Quotient.exists_rep (H.symm x)
  let N := (chosenCanonicalModel hA m).model
  obtain ⟨D', t⟩ := originalFNGeometricFamily D (Nat.lt_of_succ_le hg) hgenus hA m
  let E := essentialSimpleFreeClassEquiv m.marking.toHomeomorph
  let b' := E b
  have hpoint : x = ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
      ⟨TeichmullerSpace.mk m, rfl⟩⟩ := by
    have h := H.apply_symm_apply x
    rw [← hm] at h
    exact h.symm
  have haction (a : EssentialSimpleFreeClass X) : essentialSimpleFreeClassEquiv t.map a = E a :=
    essentialSimpleFreeClassEquiv_apply_eq_of_homotopic t.marking_homotopy a
  have hclasses : E '' D.cuffFreeClasses = D'.cuffFreeClasses := by
    rw [← t.cuffFreeClasses_image]
    apply image_congr
    intro a _ha
    exact (haction a).symm
  have hbD : b ∉ D.cuffFreeClasses := by rwa [D.cuffFreeClasses_eq_range L htrace]
  have hb' : b' ∉ D'.cuffFreeClasses := by
    rw [← hclasses]
    rintro ⟨a, ha, he⟩
    exact hbD (E.injective he ▸ ha)
  refine ⟨m, N, D', t, b', hpoint, rfl, hb', ?_, ?_⟩
  · intro P
    have h := markedLengthSpectrum_inverse_marking_geodesic R hg hgenus m N
      P.geodesic P.simple P.circle P.circle_trace
    rw [P.circle_class, show E.symm b' = b from E.symm_apply_apply b] at h
    change P.geodesic.length.toReal = (markedLengthSpectrum R hg hgenus (H.symm x) b : ℝ)
    rw [← hm]
    exact h.symm
  · intro j
    let c := (L j).mapHomeomorph t.map
    have hc : range c.val = range (D'.cuff j).curve := by
      change range (t.map ∘ (L j).val) = _
      rw [range_comp, htrace j, t.map_image_cuff]
    have hcclass : c.freeClass = E (L j).freeClass := by
      change essentialSimpleFreeClassEquiv t.map (L j).freeClass = _
      exact haction _
    have h := markedLengthSpectrum_inverse_marking_geodesic R hg hgenus m N
      (D'.cuff j) (D'.simple j) c hc
    rw [hcclass, E.symm_apply_apply] at h
    change (D'.cuff j).length.toReal =
      (markedLengthSpectrum R hg hgenus (H.symm x) (L j).freeClass : ℝ)
    rw [← hm]
    exact h.symm

end LowDimensionalTopology.Geometry.Teichmuller
