/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalNormalizedModelTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel

/-! A single actual real coordinate change normalizes the prescribed
ordered endpoint monodromy on the unchanged marked Riemann surface. All
side labels, the actual lift base and the entire covering square survive.
The labelled boundary normalizer is explicit: its existence is not inferred
from three distinct points without checking their orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}

/-- The same actual prescribed polygon has real representatives for all
its endpoint deck maps. No normalized model or choice of signs is assumed. -/
theorem HyperbolicSurfaceModel.exists_markedPolygon_matrix_representatives
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (e : X ≃ₜ PolygonQuotient g) (a : ℍ)
    (ha : M.halfPlaneCover a = e.symm (boundaryBase g).val) :
    ∃ γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ,
      ∀ (d : Edge g) (z : ℍ), γ d • z = M.markedPolygonEndpointDeck e a ha d • z := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hrep (d : Edge g) : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      ∀ z : ℍ, A • z = M.markedPolygonEndpointDeck e a ha d • z := by
    obtain ⟨A, _hA, hacts⟩ := exists_uniformization_matrix_representative hp
      (M.markedPolygonEndpointDeck e a ha d) a
    exact ⟨A, hacts⟩
  choose γ hγ using hrep
  exact ⟨γ, hγ⟩

/-- Coordinate adjustment keeps the entire prescribed endpoint system,
including the actual lift base, on the same original marked target. -/
theorem MarkedRiemannSurface.exists_adjusted_markedPolygon_model
    (m : MarkedRiemannSurface.{0, 0} R)
    (M : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (e : X ≃ₜ PolygonQuotient g) (a : ℍ)
    (ha : M.halfPlaneCover a =
      (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
    (γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hγ : ∀ (d : Edge g) (z : ℍ), γ d • z =
      M.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e) a ha d • z)
    (U : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ N : HyperbolicSurfaceModel m.surface.toRiemannSurface,
      (∀ z : ℍ, N.halfPlaneCover z = M.halfPlaneCover (U⁻¹ • z)) ∧
      ∃ hb : N.halfPlaneCover (U • a) =
        (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val,
        ∀ (d : Edge g) (z : ℍ), (U * γ d * U⁻¹) • z =
          N.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e)
            (U • a) hb d • z := by
  obtain ⟨N, hcover, _hgroup⟩ := M.exists_adjusted_halfPlane_model U
  have hb : N.halfPlaneCover (U • a) =
      (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val := by
    rw [hcover, inv_smul_smul, ha]
  have hF : LiZhongQC.IsLift M.halfPlaneCover N.halfPlaneCover
      (m.marking.toHomeomorph.symm.trans m.marking.toHomeomorph) (Homeomorph.smul U) := by
    intro z
    change N.halfPlaneCover (U • z) = m.marking.toHomeomorph (m.marking.toHomeomorph.symm
      (M.halfPlaneCover z))
    rw [hcover, inv_smul_smul, m.marking.toHomeomorph.apply_symm_apply]
  refine ⟨N, hcover, hb, fun d z => ?_⟩
  have hinter := m.markedPolygonEndpointDeck_intertwines_lift m M N e a (U • a)
    ha hb (Homeomorph.smul U) hF rfl d (U⁻¹ • z)
  simpa only [Homeomorph.smul_apply, smul_inv_smul, ← hγ, mul_smul] using hinter.symm

/-- An actual labelled positive boundary normalizer produces the full
original normalized model, preserving every prescribed endpoint deck map. -/
theorem exists_normalizedCanonicalModel_of_endpoint_normalizer
    (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (m : MarkedRiemannSurface.{0, 0} R)
    (M : HyperbolicSurfaceModel m.surface.toRiemannSurface) (a : ℍ)
    (ha : M.halfPlaneCover a =
      (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
    (γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hγ : ∀ (d : Edge g) (z : ℍ), γ d • z =
      M.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e) a ha d • z)
    (α betaAttract betaRepel : ExtendedComplex)
    (hα : MobiusAttractiveFixedPoint (realSLMobius (γ (finalHandle hg, 0))) α)
    (hβ : IsMobiusAttractingRepellingPair (realSLMobius (γ (finalHandle hg, 1))) betaAttract betaRepel)
    (U : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hUα : (realSLMobius U).val α = (1 : ℂ))
    (hUbetaAttract : (realSLMobius U).val betaAttract = ∞)
    (hUbetaRepel : (realSLMobius U).val betaRepel = (0 : ℂ)) :
    ∃ P : NormalizedCanonicalFuchsianModel hg e m,
      P.liftBase = U • a ∧
      (∀ z : ℍ, P.model.halfPlaneCover z = M.halfPlaneCover (U⁻¹ • z)) ∧
      P.matrices = fun d => U * γ d * U⁻¹ := by
  obtain ⟨N, hcover, hb, hrep⟩ := m.exists_adjusted_markedPolygon_model M e a ha γ hγ U
  have hα' : MobiusAttractiveFixedPoint
      (realSLMobius (U * γ (finalHandle hg, 0) * U⁻¹)) (1 : ℂ) := by
    obtain ⟨r, hr⟩ := hα
    have hh := hr.conjugation (realSLMobius U)
    rw [hUα] at hh
    exact ⟨(realSLMobius U).val r, by simpa only [map_mul, map_inv] using hh⟩
  have hβ' : IsMobiusAttractingRepellingPair
      (realSLMobius (U * γ (finalHandle hg, 1) * U⁻¹)) ∞ (0 : ℂ) := by
    have hh := hβ.conjugation (realSLMobius U)
    rw [hUbetaAttract, hUbetaRepel] at hh
    simpa only [map_mul, map_inv] using hh
  exact ⟨{
    model := N
    liftBase := U • a
    liftBase_proj := hb
    matrices := fun d => U * γ d * U⁻¹
    represents := hrep
    alpha_attracting := hα'
    beta_attracting_repelling := hβ' }, rfl, hcover, rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller
