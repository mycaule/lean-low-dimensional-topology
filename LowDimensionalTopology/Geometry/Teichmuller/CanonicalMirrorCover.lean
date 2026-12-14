/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectedUniformization
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalEndpointModelNormalization
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Conjugacy.ConjugacyClasses

/-! The unchanged original carrier with its actual conjugate complex atlas
has the genuine reflected half-plane covering. Covering uniqueness then
transports every same prescribed polygon endpoint deck map through that
one reflection. No permutation of the ordered polygon sides occurs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Complex
open scoped UpperHalfPlane OnePoint ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius GeneralQC

/-- Reflection in the actual imaginary axis as a whole-plane homeomorphism. -/
def canonicalAxisReflection : ℍ ≃ₜ ℍ :=
  (HalfPlaneLine.reflectionIsometry (.vertical 0)).toHomeomorph

theorem canonicalAxisReflection_coe (z : ℍ) :
    (canonicalAxisReflection z : ℂ) = -conj (z : ℂ) := by
  change (verticalReflection 0 z : ℂ) = _
  rw [verticalReflection_coe]
  simp

theorem canonicalAxisReflection_involutive (z : ℍ) :
    canonicalAxisReflection (canonicalAxisReflection z) = z := by
  apply UpperHalfPlane.ext
  simp only [canonicalAxisReflection_coe, map_neg, Complex.conj_conj, neg_neg]

private def lowerNegation (z : ℍ) : originalMirrorLowerDomain :=
  ⟨-(z : ℂ), by change -z.im < 0; exact neg_neg_of_pos z.im_pos⟩

private theorem lowerNegation_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) lowerNegation := by
  have hc : Continuous lowerNegation :=
    UpperHalfPlane.continuous_coe.neg.subtype_mk _
  intro z
  apply mdifferentiableAt_iff_target.mpr
  refine ⟨hc.continuousAt, ?_⟩
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ => -(w : ℂ)) z
  exact UpperHalfPlane.mdifferentiable_coe.neg z

/-- The actual conjugate atlas on the same point set has the reflected
original covering, retaining its entire pointwise covering square. -/
theorem exists_canonicalMirror_halfPlane_model
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ N : HyperbolicSurfaceModel (originalMirrorNative R.toSourceClosedRS).toRiemannSurface,
      ∀ z : ℍ, N.halfPlaneCover (canonicalAxisReflection z) = M.halfPlaneCover z := by
  let S := R.toSourceClosedRS
  let Rm := originalMirrorNative S
  let p₀ : ℍ → S.carrier := M.halfPlaneCover
  let p : ℍ → S.carrier := fun z => M.halfPlaneCover (canonicalAxisReflection z)
  have hp : IsCoveringMap p := M.halfPlaneCover_covering.comp_homeomorph canonicalAxisReflection
  have hs : Function.Surjective p := M.halfPlaneCover_surjective.comp canonicalAxisReflection.surjective
  have hmd : letI : ChartedSpace ℂ X := S.chartedSpace
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) M.halfPlaneCover := by
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    have ha' : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ)
        (RiemannAtlas.ofManifold X) M.halfPlaneCover := by
      rw [RiemannAtlas.ofManifold_toChartedSpace R.toRiemannAtlas]
      exact M.halfPlaneCover_analytic
    exact ha'.contMDiff_ofManifold.mdifferentiable (by simp)
  have hmirror := originalMirrorCover_mdifferentiable S p₀ hmd
  have heq : (fun z : ℍ => originalMirrorCover p₀ (lowerNegation z)) = p := by
    funext z
    rw [originalMirrorCover_apply]
    apply congrArg p₀
    apply UpperHalfPlane.ext
    rw [originalMirrorLowerConjugation_coe, canonicalAxisReflection_coe]
    simp [lowerNegation]
  have ha : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) Rm.toRiemannAtlas p := by
    let : ChartedSpace ℂ S.carrier := (originalMirrorClosedRS S).chartedSpace
    let : IsManifold 𝓘(ℂ) ω S.carrier := (originalMirrorClosedRS S).isManifold
    have hh := hmirror.comp lowerNegation_mdifferentiable
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℍ => originalMirrorCover p₀ (lowerNegation z)) at hh
    rw [heq] at hh
    exact riemannAnalyticMap_of_contMDiff_ofManifold (LiZhongQC.k22u_mdifferentiable_contMDiff hh)
  obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_halfPlaneCover_eq Rm.toRiemannSurface p hp ha hs
  refine ⟨N, fun z => ?_⟩
  rw [hN]
  change M.halfPlaneCover (canonicalAxisReflection (canonicalAxisReflection z)) = _
  rw [canonicalAxisReflection_involutive]

/-- Any actual whole-cover intertwiner, including the reflection between
the original and conjugate atlases, transports every identical polygon side. -/
theorem markedPolygonEndpointDeck_intertwines_same_cover_square
    {X : Type} [TopologicalSpace X] {R S : RiemannSurface X} {g : ℕ}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (e : X ≃ₜ PolygonQuotient g) (a b : ℍ)
    (ha : M.halfPlaneCover a = e.symm (boundaryBase g).val)
    (hb : N.halfPlaneCover b = e.symm (boundaryBase g).val)
    (F : ℍ ≃ₜ ℍ) (hF : ∀ z, N.halfPlaneCover (F z) = M.halfPlaneCover z)
    (hab : F a = b) (d : Edge g) (z : ℍ) :
    N.markedPolygonEndpointDeck e b hb d • F z = F (M.markedPolygonEndpointDeck e a ha d • z) := by
  let α := M.markedPolygonLoopLift e a ha d
  let β := N.markedPolygonLoopLift e b hb d
  have hα := M.markedPolygonLoopLift_spec e a ha d
  have hβ := N.markedPolygonLoopLift_spec e b hb d
  have hpaths : (F : ℍ → ℍ) ∘ α = (β : unitInterval → ℍ) := by
    apply N.halfPlaneCover_covering.eq_of_comp_eq
      (F.continuous.comp α.continuous) β.continuous ?_ (0 : unitInterval) ?_
    · funext t
      change N.halfPlaneCover (F (α t)) = N.halfPlaneCover (β t)
      rw [hF]
      exact (congrFun hα.1 t).trans (congrFun hβ.1 t).symm
    · change F (α 0) = β 0
      rw [hα.2.1, hβ.2.1, hab]
  have hpoint : N.markedPolygonEndpointDeck e b hb d • b =
      F (M.markedPolygonEndpointDeck e a ha d • a) := by
    have hh := congrFun hpaths (1 : unitInterval)
    change F (α 1) = β 1 at hh
    rw [hα.2.2, hβ.2.2] at hh
    exact hh.symm
  have hwhole : (fun y : ℍ => N.markedPolygonEndpointDeck e b hb d • F y) =
      fun y => F (M.markedPolygonEndpointDeck e a ha d • y) := by
    apply N.halfPlaneCover_covering.eq_of_comp_eq
      ((continuous_const_smul _).comp F.continuous)
      (F.continuous.comp (continuous_const_smul _)) ?_ a ?_
    · funext y
      change N.halfPlaneCover (N.markedPolygonEndpointDeck e b hb d • F y) =
        N.halfPlaneCover (F (M.markedPolygonEndpointDeck e a ha d • y))
      rw [deck.proj_smul (N.markedPolygonEndpointDeck e b hb d) (F y),
        hF (M.markedPolygonEndpointDeck e a ha d • y),
        deck.proj_smul (M.markedPolygonEndpointDeck e a ha d) y, hF y]
    · change N.markedPolygonEndpointDeck e b hb d • F a =
        F (M.markedPolygonEndpointDeck e a ha d • a)
      rw [hab]
      exact hpoint
  exact congrFun hwhole z

end LowDimensionalTopology.Geometry.Teichmuller
