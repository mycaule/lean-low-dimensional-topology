/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConstructedCoordinatePath
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFixedTargetSequence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedTransportComposition
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedNativeTarget

/-! Actual angular deformations based at an arbitrary marked target return
to the original reference through the genuine QC reference-change isometry.
Only the original real branch is used; no FN coordinates on the new
reference and no arbitrary-target coordinate axis are assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian NormalizedCoefficientTransport
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The actual inverse reference map reads the same final target with the
smooth composite marking. The original intermediate marking is retained. -/
theorem referenceChange_to_original_composed_marking
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    (m : MarkedRiemannSurface.{0, 0} R) (hS : m.surface.HasGenus g)
    (he : let := R.toRiemannAtlas.toChartedSpace
      let := m.surface.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS m.marking.toHomeomorph)
    (n : MarkedRiemannSurface.{0, 0} m.surface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    TeichmullerSpace.referenceChangeEquiv m.surface R hg hS hR m.marking.toHomeomorph.symm
      (LiZhongQC.s28q_isQCRS_symm he) (TeichmullerSpace.mk n) =
        TeichmullerSpace.mk (originalFNComposedMarkedSurface m n) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := m.surface.toRiemannAtlas.isManifold
  dsimp only
  apply TeichmullerSpace.toSource_injective R
  rw [TeichmullerSpace.toSource_referenceChangeEquiv]
  rfl

/-- A genuine continuous angular class path on the actual target gives a
continuous path through its original marked class. Continuity is transported
by the actual QC metric and the original Fricke coordinates. -/
theorem continuous_original_composed_class_path
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (m : MarkedRiemannSurface.{0, 0} R) (hS : m.surface.HasGenus g)
    (he : let := R.toRiemannAtlas.toChartedSpace
      let := m.surface.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS m.marking.toHomeomorph) :
    let mS := TeichmullerSpace.qcMetricSpace m.surface hg hS
    let : TopologicalSpace (TeichmullerSpace.{0, 0} m.surface) :=
      mS.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∀ γ : C(ℝ, TeichmullerSpace.{0, 0} m.surface), γ 0 = TeichmullerSpace.basePoint m.surface →
    let := nativeFrickeTopology hA
    ∃ δ : C(ℝ, TeichmullerSpace.{0, 0} R), δ 0 = TeichmullerSpace.mk m ∧
      ∀ (t : ℝ) (n : MarkedRiemannSurface.{0, 0} m.surface),
        TeichmullerSpace.mk n = γ t →
          TeichmullerSpace.mk (originalFNComposedMarkedSurface m n) = δ t := by
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro γ hγ
  let : MetricSpace (TeichmullerSpace.{0, 0} m.surface) := TeichmullerSpace.qcMetricSpace m.surface hg hS
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := TeichmullerSpace.qcMetricSpace R hg hR
  let : TopologicalSpace (TeichmullerSpace.{0, 0} m.surface) :=
    (TeichmullerSpace.qcMetricSpace m.surface hg hS).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    (TeichmullerSpace.qcMetricSpace R hg hR).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let B := TeichmullerSpace.referenceChangeEquiv m.surface R hg hS hR
    m.marking.toHomeomorph.symm (LiZhongQC.s28q_isQCRS_symm he)
  have hBc :
      @Continuous (TeichmullerSpace.{0, 0} m.surface) (TeichmullerSpace.{0, 0} R)
        (TeichmullerSpace.qcMetricSpace m.surface hg hS).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (TeichmullerSpace.qcMetricSpace R hg hR).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace B :=
    (TeichmullerSpace.referenceChangeEquiv_isometry_fromQC m.surface R hg hS hR
      m.marking.toHomeomorph.symm (LiZhongQC.s28q_isQCRS_symm he)).continuous
  have hfricke := (nativeFrickeCoordinateContinuity R hg hR e hA).comp (hBc.comp γ.continuous)
  let := nativeFrickeTopology hA
  let δ : C(ℝ, TeichmullerSpace.{0, 0} R) :=
    ⟨fun t => B (γ t), continuous_induced_rng.mpr hfricke⟩
  refine ⟨δ, ?_, ?_⟩
  · change B (γ 0) = _
    rw [hγ]
    have hbase := referenceChange_to_original_composed_marking R hg hR m hS he
      (MarkedRiemannSurface.refl m.surface)
    refine hbase.trans (Quotient.sound ?_)
    refine ⟨Homeomorph.refl m.carrier, ?_, ?_⟩
    · exact RiemannAnalyticMap.id m.surface.toRiemannAtlas
    · exact ContinuousMap.Homotopic.refl m.markingMap
  · intro t n hn
    change _ = B (γ t)
    rw [← hn]
    exact (referenceChange_to_original_composed_marking R hg hR m hS he n).symm


section Coordinates
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable (D₀ : OriginalFNRealization M inc)

/-- Actual target lengths and circle phases along a continuous marked
path determine its complete real coordinate line. No injectivity or
surjectivity property of the real coordinate map is required. -/
theorem originalFN_coordinates_of_target_pants_path_at_marked_target
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m E)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = E.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (m : MarkedRiemannSurface.{0, 0} R)
    {N₁ : HyperbolicSurfaceModel m.surface.toRiemannSurface} (D₁ : OriginalFNRealization N₁ inc)
    (j : Fin (3 * g - 3)) (a : ℝ) :
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m)
    ∀ (δ : C(ℝ, TeichmullerSpace.{0, 0} R)), δ 0 = TeichmullerSpace.mk m →
      ∀ (n : ℝ → MarkedRiemannSurface.{0, 0} R)
        (N : ∀ t, HyperbolicSurfaceModel (n t).surface.toRiemannSurface)
        (E : ∀ t, OriginalFNRealization (N t) inc)
        (_u : ∀ t, OriginalFNMarkedTransport D₀ (n t) (E t)),
        (∀ t, TeichmullerSpace.mk (n t) = δ t) →
        (∀ t k, ((E t).cuff k).length = (D₁.cuff k).length) →
        (∀ t k, (E t).phase k =
          if k = j then D₁.phase k * Circle.exp (a * t) else D₁.phase k) →
        ∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
          ((F x₀).1, Function.update (F x₀).2 j ((F x₀).2 j + a * t)) := by
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m)
  dsimp only
  intro δ hδ₀ n N E u hn hlength hphase
  have hcoordinates := originalFNRealCoordinateMap_analytic_and_coordinates_from_reference
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  have hx (t : ℝ) : nativeFrickeHomeomorph hA hAlt (δ t) =
      ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk (n t)),
        ⟨TeichmullerSpace.mk (n t), rfl⟩⟩ :=
    Subtype.ext (congrArg (finiteFrickeCoordinates hA) (hn t).symm)
  have hlen (t : ℝ) (k : Fin (3 * g - 3)) :
      ((F (nativeFrickeHomeomorph hA hAlt (δ t))).1 k : ℝ) = ((E t).cuff k).length.toReal := by
    rw [hx t]
    exact (hcoordinates.2 (n t) (N t) (E t) (u t) k).1
  have hph (t : ℝ) (k : Fin (3 * g - 3)) :
      φ (nativeFrickeHomeomorph hA hAlt (δ t)) k = (E t).phase k := by
    rw [hx t]
    exact hφ (n t) (N t) (E t) (u t) k
  have hbaseLen (k : Fin (3 * g - 3)) : ((F x₀).1 k : ℝ) = (D₁.cuff k).length.toReal := by
    have hh := hlen 0 k
    rw [hδ₀] at hh
    exact hh.trans (congrArg ENNReal.toReal (hlength 0 k))
  have hbasePhase (k : Fin (3 * g - 3)) : φ x₀ k = D₁.phase k := by
    have hh := hph 0 k
    rw [hδ₀] at hh
    have hp₀ := hphase 0 k
    simp only [mul_zero, Circle.exp_zero, mul_one, ite_self] at hp₀
    exact hh.trans hp₀
  let x : C(ℝ, nativeFrickeImage hA) :=
    ⟨fun t => nativeFrickeHomeomorph hA hAlt (δ t),
      (nativeFrickeHomeomorph hA hAlt).continuous.comp δ.continuous⟩
  have hx₀ : x 0 = x₀ := congrArg (nativeFrickeHomeomorph hA hAlt) hδ₀
  apply originalFNRealCoordinateMap_eq_update_of_circle_path
    R hg hgenus hA hAlt D₀ φ Θ hΘ x₀ x hx₀ j a
  · intro t
    funext k
    apply Subtype.ext
    exact (hlen t k).trans ((congrArg ENNReal.toReal (hlength t k)).trans (hbaseLen k).symm)
  · intro t k
    change φ (nativeFrickeHomeomorph hA hAlt (δ t)) k =
      if k = j then φ x₀ k * Circle.exp (a * t) else φ x₀ k
    rw [hph t k, hbasePhase k]
    exact hphase t k

end Coordinates

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
