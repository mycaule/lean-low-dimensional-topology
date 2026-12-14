/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicFiniteIntersection
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.DiscreteSubset

/-!
# Finite crossing parameters on a lifted geodesic segment

The actual two original traces intersect finitely. A local homeomorphism
composed with an actual unit-speed lift is locally injective, so its compact
parameter intervals meet each of those finitely many fibers only finitely.
The projection can be the original cover or any adjusted cover.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

private theorem finite_Icc_preimage_of_locallyInjective
    {X : Type} [TopologicalSpace X] [T1Space X] (f : ℝ → X)
    (hf : Continuous f) (hi : IsLocallyInjective f) (S : Set X) (hS : S.Finite)
    (a b : ℝ) : {t | t ∈ Icc a b ∧ f t ∈ S}.Finite := by
  have hfiber (x : X) : (Icc a b ∩ f ⁻¹' {x}).Finite := by
    apply (isCompact_Icc.inter_right (isClosed_singleton.preimage hf)).finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    obtain ⟨U, hU, htU, hinj⟩ := hi t
    refine ⟨U, hU, ?_⟩
    ext u
    constructor
    · intro hu
      apply mem_singleton_iff.mpr
      exact hinj hu.1 htU (hu.2.2.trans ht.2.symm)
    · intro hu
      have he : u = t := mem_singleton_iff.mp hu
      subst u
      exact ⟨htU, ht⟩
  apply (hS.biUnion (fun x _ => hfiber x)).subset
  intro t ht
  exact mem_iUnion.mpr ⟨f t, mem_iUnion.mpr ⟨ht.2, ht.1, rfl⟩⟩

/-- Every compact parameter interval of an actual complete unit-speed
lift crosses another distinct original closed-geodesic trace only finitely.
The given projection need only be a local homeomorphism. -/
theorem OriginalClosedGeodesic.finite_lift_intersection_parameters
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q τ : OriginalClosedGeodesic M)
    (hne : range τ.curve ≠ range q.curve) (p : ℍ → X) (hp : IsLocalHomeomorph p)
    (γ : ℝ → ℍ) (hγ : IsHGeodesicParam γ)
    (hτ : range τ.curve = p '' range γ) (a b : ℝ) :
    {t | t ∈ Icc a b ∧ p (γ t) ∈ range q.curve}.Finite := by
  let := R.t2Space
  have hfinite := finite_Icc_preimage_of_locallyInjective (p ∘ γ)
    (hp.continuous.comp hγ.1.continuous)
    (hp.isLocallyInjective.comp_right hγ.1.continuous hγ.1.injective)
    (range τ.curve ∩ range q.curve) (τ.finite_inter_of_trace_ne q hne) a b
  apply hfinite.subset
  intro t ht
  refine ⟨ht.1, ?_, ht.2⟩
  rw [hτ]
  exact ⟨γ t, mem_range_self t, rfl⟩

/-- The uniformization version applies directly to an adjusted projection
without changing the original model of either given geodesic. -/
theorem OriginalClosedGeodesic.finite_lift_intersection_parameters_of_uniformization
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q τ : OriginalClosedGeodesic M)
    (hne : range τ.curve ≠ range q.curve)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (γ : ℝ → ℍ) (hγ : IsHGeodesicParam γ)
    (hτ : range τ.curve = p '' range γ) (a b : ℝ) :
    {t | t ∈ Icc a b ∧ p (γ t) ∈ range q.curve}.Finite :=
  q.finite_lift_intersection_parameters τ hne p hp.1.isLocalHomeomorph γ hγ hτ a b

end LowDimensionalTopology.Geometry.Surfaces
