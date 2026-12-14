module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalFrickeBoundaryNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCoefficientProjection
public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceLiftNormalization

/-!
# The actual coefficient boundary in the original canonical models

The existing native coefficient projection fixes the real boundary values
of its normalized marking lift. Uniqueness transfers those values to the
given original canonical models, whose unchanged generators are intertwined.
The normalized-lift characterization and uniqueness are the credited
Li–Zhong APIs already used by the native projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation LiZhongQC
open GammaMeasurableBeltrami NormalizedCoefficientTransport TeichmullerSpace

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (P : NormalizedCanonicalFuchsianModel hg e (MarkedRiemannSurface.refl R))
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      IsUniformization (S := X) Γ (P.model.halfPlaneCover : ℍ → X))

/-- The actual chosen coefficient point has the original normalized boundary
and intertwines every unchanged canonical generator of the supplied models. -/
theorem exists_canonicalFrickeCoefficientBoundary
    (μ : Ball Γ) (m : MarkedRiemannSurface.{0, 0} R)
    (Q : NormalizedCanonicalFuchsianModel hg e m)
    (hpoint : coefficientProjectionBall R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp μ = TeichmullerSpace.mk m) :
    let := R.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    ∃ (F : ℍ ≃ₜ ℍ) (G : ExtPlane → ExtPlane),
      IsNormalizedLift P.model.halfPlaneCover Q.model.halfPlaneCover
        m.marking.toHomeomorph F G ∧
      (∀ x : ℝ, G ((x : ℂ) : ExtPlane) = ((normalizedMap μ x : ℂ) : ExtPlane)) ∧
      ∀ (d : Edge g) (z : ℍ), F (P.matrices d • z) = Q.matrices d • F z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.isManifold
  let := m.surface.t2Space
  let := m.surface.connectedSpace
  obtain ⟨K, hK⟩ := m.marking.isQCRS_of_compact m.orientation_preserving
  obtain ⟨F, G, hN, _hKF, hintertwine⟩ := P.exists_normalized_comparison_lift Q
    m.marking.toHomeomorph hK (by
      change ContinuousMap.Homotopic m.markingMap m.markingMap
      exact ContinuousMap.Homotopic.refl _)
  have he := Classical.choose_spec (teichGamma_equiv_teichSpace hg
    (R.sourceHasGenus hgenus (canonicalHandleGroupPresentation g)) hΓ hfree hp)
  have hclass : sourceGammaEquiv R hg hgenus (canonicalHandleGroupPresentation g)
      hΓ hfree hp (Quotient.mk _ (toSourceGamma μ)) = Quot.mk _ m.toSource := by
    rw [← toSource_coefficientProjectionBall R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp μ, hpoint, toSource_mk]
  obtain ⟨Γ', p', F', G', hp', hN', hboundary⟩ :=
    (he (toSourceGamma μ) m.toSource).mp hclass
  obtain ⟨ΓQ, _hΓQ, hpQ⟩ := Q.model.exists_halfPlaneCover_uniformization
  have hsame := (normalizedLift_unique hp hpQ hp' m.marking.toHomeomorph hN hN').2
  have hsolution : normalizedMap μ = fMuSym (toSourceGamma μ).val.val := by
    simpa only [fromSourceGamma_toSourceGamma] using normalizedMap_fromSourceGamma (toSourceGamma μ)
  refine ⟨F, G, hN, ?_, hintertwine⟩
  intro x
  calc
    G ((x : ℂ) : ExtPlane) = G' ((x : ℂ) : ExtPlane) :=
      hsame (s27t_mem_closure_real x)
    _ = ((fMuSym (toSourceGamma μ).val.val x : ℂ) : ExtPlane) := hboundary x
    _ = ((normalizedMap μ x : ℂ) : ExtPlane) := by rw [hsolution]

end LowDimensionalTopology.Geometry.Teichmuller
