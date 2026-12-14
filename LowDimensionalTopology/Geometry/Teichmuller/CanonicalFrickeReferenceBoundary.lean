module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeBoundaryMatrixRecovery
public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceChange

/-!
# The original canonical boundary after changing the actual reference

The supplied canonical model of any original marked point becomes the
reference uniformization. The reference map precomposes markings by that
point's actual inverse marking. Normalized-lift uniqueness then identifies
the same original generators with the genuine coefficient boundary.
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
    {e : X ≃ₜ PolygonQuotient g} (m₀ : MarkedRiemannSurface.{0, 0} R)
    (hgenus₀ : m₀.surface.HasGenus g)
    (he₀ : let := R.toRiemannAtlas.toChartedSpace
      let := m₀.surface.toRiemannAtlas.toChartedSpace; IsQCRS m₀.marking.toHomeomorph)
    (P : NormalizedCanonicalFuchsianModel hg e m₀)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hp : let := m₀.surface.toRiemannAtlas.toChartedSpace;
      IsUniformization Γ P.model.halfPlaneCover)

/-- The actual reference coefficient fixes the boundary of the normalized
lift between the two original canonical models. -/
theorem exists_canonicalFrickeReferenceCoefficientBoundary
    (μ : Ball Γ) (m : MarkedRiemannSurface.{0, 0} R)
    (Q : NormalizedCanonicalFuchsianModel hg e m)
    (hpoint : coefficientProjectionBall m₀.surface hg hgenus₀
      (canonicalHandleGroupPresentation g) hΓ hfree hp μ =
        referenceChangeEquiv R m₀.surface hg hgenus hgenus₀
          m₀.marking.toHomeomorph he₀ (TeichmullerSpace.mk m)) :
    let := m₀.surface.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    ∃ (F : ℍ ≃ₜ ℍ) (G : ExtPlane → ExtPlane),
      IsNormalizedLift P.model.halfPlaneCover Q.model.halfPlaneCover
        (m₀.marking.toHomeomorph.symm.trans m.marking.toHomeomorph) F G ∧
      (∀ x : ℝ, G ((x : ℂ) : ExtPlane) = ((normalizedMap μ x : ℂ) : ExtPlane)) ∧
      ∀ (d : Edge g) (z : ℍ), F (P.matrices d • z) = Q.matrices d • F z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := m₀.surface.toRiemannAtlas.toChartedSpace
  let := m₀.surface.toRiemannAtlas.isManifold
  let := m₀.surface.t2Space
  let := m₀.surface.connectedSpace
  let := m₀.surface.compactSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.isManifold
  let := m.surface.t2Space
  let := m.surface.connectedSpace
  let f := m₀.marking.toHomeomorph.symm.trans m.marking.toHomeomorph
  let n := SourceReferenceChange.marked m₀.marking.toHomeomorph he₀ m.toSource
  obtain ⟨K, hK⟩ := n.qc
  have hmark : (ContinuousMap.ofClass f).comp m₀.markingMap = m.markingMap := by
    ext x
    change m.marking.toHomeomorph
      (m₀.marking.toHomeomorph.symm (m₀.marking.toHomeomorph x)) = m.marking.toHomeomorph x
    rw [Homeomorph.symm_apply_apply]
  obtain ⟨F, G, hN, _hKF, hintertwine⟩ := P.exists_normalized_comparison_lift Q
    f hK (by rw [hmark])
  have he := Classical.choose_spec (teichGamma_equiv_teichSpace hg
    (m₀.surface.sourceHasGenus hgenus₀ (canonicalHandleGroupPresentation g)) hΓ hfree hp)
  have hclass : sourceGammaEquiv m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
      hΓ hfree hp (Quotient.mk _ (toSourceGamma μ)) = Quot.mk _ n := by
    rw [← toSource_coefficientProjectionBall m₀.surface hg hgenus₀
      (canonicalHandleGroupPresentation g) hΓ hfree hp μ, hpoint,
      toSource_referenceChangeEquiv, toSource_mk]
    rfl
  obtain ⟨Γ', p', F', G', hp', hN', hboundary⟩ := (he (toSourceGamma μ) n).mp hclass
  obtain ⟨ΓQ, _hΓQ, hpQ⟩ := Q.model.exists_halfPlaneCover_uniformization
  have hsame := (normalizedLift_unique hp hpQ hp' f hN hN').2
  have hsolution : normalizedMap μ = fMuSym (toSourceGamma μ).val.val := by
    simpa only [fromSourceGamma_toSourceGamma] using normalizedMap_fromSourceGamma (toSourceGamma μ)
  refine ⟨F, G, hN, ?_, hintertwine⟩
  intro x
  calc
    G ((x : ℂ) : ExtPlane) = G' ((x : ℂ) : ExtPlane) :=
      hsame (s27t_mem_closure_real x)
    _ = ((fMuSym (toSourceGamma μ).val.val x : ℂ) : ExtPlane) := hboundary x
    _ = ((normalizedMap μ x : ℂ) : ExtPlane) := by rw [hsolution]

/-- The inverse of the actual reference change retains the same original
Fricke coordinate vector, recovered from its reference coefficient boundary. -/
theorem finiteFrickeCoordinates_reference_coefficient_boundary
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (μ : Ball Γ) (i : Fin (g - 1)) (b : Fin 2)
    (u v : ℝ) (huv : u ≠ v)
    (hu : P.firstBookMatrix i b 1 0 * u + P.firstBookMatrix i b 1 1 ≠ 0)
    (hv : P.firstBookMatrix i b 1 0 * v + P.firstBookMatrix i b 1 1 ≠ 0) :
    let f : ℝ → ℝ := fun x => (normalizedMap μ x).re
    let M := P.firstBookMatrix i b
    ambientFirstBookTriple (finiteFrickeCoordinates hA
      ((referenceChangeEquiv R m₀.surface hg hgenus hgenus₀ m₀.marking.toHomeomorph he₀).symm
        (coefficientProjectionBall m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
          hΓ hfree hp μ))) i b =
      bookCoordinatesFromBoundary (f u) (f v) (f (M 0 0 / M 1 0))
        (f ((M 0 0 * u + M 0 1) / (M 1 0 * u + M 1 1)))
        (f ((M 0 0 * v + M 0 1) / (M 1 0 * v + M 1 1))) := by
  let E := referenceChangeEquiv R m₀.surface hg hgenus hgenus₀ m₀.marking.toHomeomorph he₀
  let q := E.symm (coefficientProjectionBall m₀.surface hg hgenus₀
    (canonicalHandleGroupPresentation g) hΓ hfree hp μ)
  let m := Quotient.out q
  let Q := chosenCanonicalModel hA m
  have hqm : q = TeichmullerSpace.mk m := (Quotient.out_eq q).symm
  have hpoint : coefficientProjectionBall m₀.surface hg hgenus₀
      (canonicalHandleGroupPresentation g) hΓ hfree hp μ = E (TeichmullerSpace.mk m) := by
    rw [← hqm]
    exact (E.apply_symm_apply _).symm
  let := m₀.surface.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨F, G, hN, hboundary, hintertwine⟩ :=
    exists_canonicalFrickeReferenceCoefficientBoundary R hg hgenus m₀ hgenus₀ he₀
      P hΓ hfree hp μ m Q hpoint
  obtain ⟨f, hf, _hmono, _hf0, _hf1⟩ :=
    s27g_bdry_real hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2
  have hreal (x : ℝ) : (normalizedMap μ x).re = f x := by
    have h := OnePoint.coe_injective ((hboundary x).symm.trans (hf x))
    simpa only [Complex.ofReal_re] using congrArg Complex.re h
  have hboundary' (x : ℝ) : G ((x : ℂ) : ExtPlane) =
      ((((normalizedMap μ x).re : ℝ) : ℂ) : ExtPlane) := by
    rw [hreal]
    exact hf x
  change ambientFirstBookTriple (finiteFrickeCoordinates hA q) i b = _
  rw [hqm, finiteFrickeCoordinates_eq_model hA Q, ambientFirstBookTriple_model]
  exact (P.firstBookCoordinates_fromBoundary Q hN.2.1 hN.2.2.2.2
    hboundary' hintertwine i b u v huv hu hv).symm

end LowDimensionalTopology.Geometry.Teichmuller
