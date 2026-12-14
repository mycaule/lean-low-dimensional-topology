/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedTransportComposition
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTargetReferenceChange
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularDisjointClassLengths
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeCanonicalEmbedding
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeDomain
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A positive smooth self marking with its actual ordered pants transport
acts by one constant full-angle translation. Its single identity-marking
value fixes that translation on the entire original native space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation TeichmullerSpace

/-- The unchanged original surface, marked by the supplied positive smooth
self equivalence. -/
def originalFNSelfMarkedSurface
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph) :
    MarkedRiemannSurface.{0,0} R where
  carrier := X
  topology := inferInstance
  surface := R
  marking := f
  orientation_preserving := hf

/-- Precomposition by the same actual smooth self marking, expressed by
the original inverse-reference-change equivalence. -/
def originalFNSelfMarkingAction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph) :
    TeichmullerSpace.{0,0} R ≃ TeichmullerSpace.{0,0} R := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.compactSpace
  have hqc := f.isQCRS_of_compact hf
  exact referenceChangeEquiv R R hg hgenus hgenus f.toHomeomorph.symm
    (LiZhongQC.s28q_isQCRS_symm hqc)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph)

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3*g-3)
local notation "H" => nativeFrickeHomeomorph hA hAlt
local notation "F" => originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "mF" => originalFNSelfMarkedSurface R f hf
local notation "P" => originalFNSelfMarkingAction R hg hgenus f hf

set_option backward.isDefEq.respectTransparency false in
/-- The actual action is literal precomposition on each original marked
representative, with no replacement by a coordinate-defined map. -/
theorem originalFNSelfMarkingAction_mk
    (n : MarkedRiemannSurface.{0,0} R) :
    P (TeichmullerSpace.mk n) =
      TeichmullerSpace.mk (originalFNComposedMarkedSurface mF n) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.compactSpace
  exact AngularTwist.referenceChange_to_original_composed_marking R hg hgenus mF hgenus
    (f.isQCRS_of_compact hf) n

/-- Its value at the identity is the same original self-marked surface. -/
theorem originalFNSelfMarkingAction_basePoint :
    P (basePoint R) = TeichmullerSpace.mk mF := by
  rw [show basePoint R = TeichmullerSpace.mk (MarkedRiemannSurface.refl R) from rfl,
    originalFNSelfMarkingAction_mk R hg hgenus f hf]
  apply Quotient.sound
  exact ⟨Homeomorph.refl X, RiemannAnalyticMap.id R.toRiemannAtlas,
    ContinuousMap.Homotopic.refl (mF).markingMap⟩

/-- Continuity comes from the actual QC reference-change isometry in the
unchanged original Fricke topology. -/
theorem originalFNSelfMarkingAction_continuous :
    let := nativeFrickeTopology hA
    Continuous P := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.compactSpace
  change @Continuous T T (nativeFrickeTopology hA) (nativeFrickeTopology hA) P
  rw [nativeFrickeTopology_eq_canonical R hg hgenus hA,
    beltramiTopology_eq_fromQC R hg hgenus (canonicalHandleGroupPresentation g)]
  let := fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
  exact (referenceChangeEquiv_isometry_fromQC R R hg hgenus hgenus f.toHomeomorph.symm
    (LiZhongQC.s28q_isQCRS_symm (f.isQCRS_of_compact hf))).continuous

include hφ in
set_option backward.isDefEq.respectTransparency false in
/-- Composing the actual complete ordered pants transports preserves the
same prescribed circle phases at every marked point. -/
theorem originalFNSelfMarkingAction_circlePhase
    (tf : OriginalFNMarkedTransport D₀ mF D₀) (q : T) (k : I) :
    let := nativeFrickeTopology hA
    φ (H (P q)) k = φ (H q) k := by
  let := nativeFrickeTopology hA
  change φ (H (P q)) k = φ (H q) k
  refine Quotient.inductionOn q ?_
  intro n
  obtain ⟨D, tn⟩ := originalFNGeometricFamily D₀ hg hgenus hA n
  have hp := originalFNSelfMarkingAction_mk R hg hgenus f hf n
  exact (congrArg (fun a : T => φ (H a) k) hp).trans
    ((hφ (originalFNComposedMarkedSurface mF n) (chosenCanonicalModel hA n).model
      D (tf.comp tn) k).trans (hφ n (chosenCanonicalModel hA n).model D tn k).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The same actual self transport preserves every original cuff length
on the entire marked space. -/
theorem originalFNSelfMarkingAction_lengths
    (tf : OriginalFNMarkedTransport D₀ mF D₀) (q : T) :
    let := nativeFrickeTopology hA
    (F (H (P q))).1 = (F (H q)).1 := by
  let := nativeFrickeTopology hA
  change (F (H (P q))).1 = (F (H q)).1
  funext k
  apply Subtype.ext
  change markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff k).toLoop
      ((H).symm (H (P q))) =
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff k).toLoop ((H).symm (H q))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  refine Quotient.inductionOn q ?_
  intro n
  exact (congrArg (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff k).toLoop)
    (originalFNSelfMarkingAction_mk R hg hgenus f hf n)).trans
      (markedGeodesicLength_composed_of_freelyHomotopic R (Nat.succ_le_of_lt hg) hgenus
        mF hgenus (D₀.cuff k).toLoop (D₀.cuff k).toLoop (tf.cuff_orientation k) n)

include hφ hΘ in
set_option backward.isDefEq.respectTransparency false in
/-- One actual real-angle value at the identity determines the entire
global branch displacement of the same self-marking action. -/
theorem originalFNSelfMarkingAction_global_coordinates
    (tf : OriginalFNMarkedTransport D₀ mF D₀) (δ : I → ℝ)
    (hbase : ∀ k, Θ (H (TeichmullerSpace.mk mF)) k =
      Θ (H (basePoint R)) k + δ k) :
    let := nativeFrickeTopology hA
    ∀ q : T, (F (H (P q))).1 = (F (H q)).1 ∧
      ∀ k, Θ (H (P q)) k = Θ (H q) k + δ k := by
  let := nativeFrickeTopology hA
  change ∀ q : T, (F (H (P q))).1 = (F (H q)).1 ∧
    ∀ k, Θ (H (P q)) k = Θ (H q) k + δ k
  let : ConnectedSpace (nativeFrickeImage hA) := isConnected_iff_connectedSpace.mp
    (nativeFrickeImage_domain R hg hgenus hA hAlt).2.1
  let : ConnectedSpace T := (H).symm.surjective.connectedSpace (H).symm.continuous
  have hPc := originalFNSelfMarkingAction_continuous R hg hgenus hA f hf
  intro q
  refine ⟨originalFNSelfMarkingAction_lengths R hg hgenus hA hAlt D₀ Θ f hf tf q, ?_⟩
  intro k
  let U : T → ℝ := fun a => Θ (H (P a)) k - Θ (H a) k
  have hUc : Continuous U :=
    ((continuous_apply k).comp (Θ.continuous.comp ((H).continuous.comp hPc))).sub
      ((continuous_apply k).comp (Θ.continuous.comp (H).continuous))
  have hUexp (a : T) : Circle.exp (U a) = 1 := by
    have he := originalFNSelfMarkingAction_circlePhase R hg hgenus hA hAlt D₀ φ hφ f hf tf a k
    have ha := congrFun (hΘ k) (H a)
    have hp := congrFun (hΘ k) (H (P a))
    change Circle.exp (Θ (H a) k) = φ (H a) k at ha
    change Circle.exp (Θ (H (P a)) k) = φ (H (P a)) k at hp
    change Circle.exp (Θ (H (P a)) k - Θ (H a) k) = 1
    rw [Circle.exp_sub, hp, ha, he, div_self']
  have hconst := Circle.isCoveringMap_exp.const_of_comp hUc
    (fun a b => (hUexp a).trans (hUexp b).symm) q (basePoint R)
  have hz := hbase k
  rw [← originalFNSelfMarkingAction_basePoint R hg hgenus f hf] at hz
  dsimp only [U] at hconst
  linarith only [hconst, hz]

end LowDimensionalTopology.Geometry.Teichmuller
