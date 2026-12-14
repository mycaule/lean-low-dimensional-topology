module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneUniformization

/-!
# A native hyperbolic model with a prescribed analytic covering projection

The model uses the actual Mobius deck quotient of the given cover. Its
half-plane projection is the same function, with the original target atlas.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

/-- An actual analytic half-plane cover supplies a native model retaining
its entire covering projection. -/
theorem exists_hyperbolicSurfaceModel_halfPlaneCover_eq
    {X : Type*} [TopologicalSpace X] (R : RiemannSurface X) (p : ℍ → X)
    (hp : IsCoveringMap p)
    (ha : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) R.toRiemannAtlas p)
    (hs : Function.Surjective p) :
    ∃ M : HyperbolicSurfaceModel R, M.halfPlaneCover = p := by
  let := R.t2Space
  obtain ⟨c, hc, _hcinv⟩ := LiZhongQC.s22c6_cayley_diffeomorph
  have hceq : (c : ℍ → standardUnitDiscOpens) = halfPlaneToDisc := by
    funext z
    apply Subtype.ext
    exact (hc z).trans
      (show LiZhongQC.cayley (z : ℂ) = (halfPlaneToDisc z : ℂ) from rfl)
  have hcayley : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ)
      standardUnitDiscRiemannSurface.toRiemannAtlas halfPlaneToDisc := by
    rw [← hceq]
    exact riemannAnalyticMap_of_contMDiff_ofManifold c.contMDiff_toFun
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hE : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ)
      discRiemannSurface.toRiemannAtlas E :=
    (riemannAnalyticMap_homeomorph_symm standardUnitDiscHomeomorph
      standardUnitDiscHomeomorph_analytic).comp hcayley
  let q : extendedUnitDisc → X := p ∘ E.symm
  have hq : IsCoveringMap q := hp.comp_homeomorph E.symm
  have hqa : RiemannAnalyticMap discRiemannSurface.toRiemannAtlas
      R.toRiemannAtlas q :=
    ha.comp (riemannAnalyticMap_homeomorph_symm E hE)
  have hqs : Function.Surjective q := hs.comp E.symm.surjective
  let M : HyperbolicSurfaceModel R :=
    { group := (discDeckMobiusHom R.toRiemannAtlas q hq hqa).range
      invariant := discDeckMobiusRange_invariant R.toRiemannAtlas q hq hqa
      discontinuous := discDeckMobiusRange_discontinuous R.toRiemannAtlas q hq hqa
      no_elliptic := fun f hf _hne =>
        discDeckMobiusRange_noElliptic R.toRiemannAtlas q hq hqa f hf
      homeomorph := (discDeckMobiusQuotientHomeomorph R.toRiemannAtlas q hq hqa hqs).symm
      analytic := riemannAnalyticMap_homeomorph_symm
        (discDeckMobiusQuotientHomeomorph R.toRiemannAtlas q hq hqa hqs)
        (discDeckMobiusQuotientHomeomorph_analytic R.toRiemannAtlas q hq hqa hqs) }
  refine ⟨M, funext fun z => ?_⟩
  change discDeckMobiusQuotientHomeomorph R.toRiemannAtlas q hq hqa hqs
    (mobiusDomainProjection (discDeckMobiusDomain R.toRiemannAtlas q hq hqa) (E z)) = p z
  rw [discDeckMobiusQuotientHomeomorph_apply_projection]
  change p (E.symm (E z)) = p z
  rw [E.symm_apply_apply]

/-- A uniformization in the given original atlas admits a native model with
exactly the same half-plane projection. -/
theorem exists_hyperbolicSurfaceModel_of_uniformization
    {X : Type*} [TopologicalSpace X] (R : RiemannSurface X)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ p) :
    ∃ M : HyperbolicSurfaceModel R, M.halfPlaneCover = p := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  have ha : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) R.toRiemannAtlas p := by
    have h := riemannAnalyticMap_of_contMDiff_ofManifold
      (LiZhongQC.k22u_mdifferentiable_contMDiff hp.2.1)
    rwa [RiemannAtlas.ofManifold_toChartedSpace] at h
  exact exists_hyperbolicSurfaceModel_halfPlaneCover_eq R p hp.1 ha hp.2.2.1

end LowDimensionalTopology.Geometry.Surfaces
