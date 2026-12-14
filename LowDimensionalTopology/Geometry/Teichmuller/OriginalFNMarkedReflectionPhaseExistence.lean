/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedReflectionFamily
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedMirrorFactory

/-! The complete original marked FN reflection geometry. The actual
compatible mirror realization, whole covering geometry, genuine shortest
seam feet and same-J native marked class square are all supplied by proved
producers. The original representative and choice invariance premises remain
inside the unchanged registered predicate; no new geometric hypothesis is
added to this proof. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation GeneralQC

/-- The original given-J marked reflection preserves every prescribed cuff
length and inverts the doubled original BV phase, for the complete actual
geometric family in the unchanged registered statement. The compatible
mirror realization and its same-J native class square are produced by the
proved geometric factory, with no additional realization or phase premise. -/
theorem originalFNMarkedReflectionPhaseGeometry_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (hJcuffs : ∀ j, J '' range (D₀.cuff j).curve = range (D₀.cuff j).curve)
    (hJpants : ∀ a, J '' (D₀.component a).val = (D₀.component a).val) :
    Unproved.Teichmuller.OriginalFNMarkedReflectionPhaseGeometry
      R hg hgenus hA hAlt D₀ J hJ hJcuffs hJpants := by
  apply originalFNMarkedReflectionPhaseGeometry_of_marked_mirror_realizations
    R hg hgenus hA hAlt D₀ J hJ hJcuffs hJpants
  intro m N D t
  exact originalFN_exists_marked_mirror_realization R hg hgenus hA D₀ J hJ hJcuffs hJpants m N D t

end LowDimensionalTopology.Geometry.Teichmuller
