module

public import LowDimensionalTopology.Statements.Teichmuller.QuadraticHorizontalCycleCarrier
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.DiscreteSubset

/-!
# Finitely many zeros on an actual compact lifted trace

The same nonzero differential and uniformizing map give a holomorphic,
nontrivial coefficient on the upper half-plane. Its zeros meet any compact
subset finitely. For the embedded circle in the horizontal carrier input,
this also gives finitely many zero times, including the repeated endpoint.
No path regularity or new parameter is asserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- The actual lifted coefficient has finitely many zeros in any compact
subset of the upper half-plane. -/
theorem native_quadratic_lift_zeros_finite_on_compact
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p, ∀ K : Set ℂ,
      IsCompact K → K ⊆ upperHalf →
      {z | z ∈ K ∧ utm_liftQD (q : X → ℂ → ℂ) p z = 0}.Finite := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp K hK hKH
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  have hne : (q : X → ℂ → ℂ) ≠ 0 := fun h => hq (Subtype.ext h)
  obtain ⟨z₁, hz₁, hψ₁⟩ := utm_liftQD_ne q.property hne hp
  have han : AnalyticOnNhd ℂ ψ upperHalf :=
    (utm_liftQD_differentiableOn q.property hp).analyticOnNhd isOpen_upperHalf
  have hcod : ∀ᶠ z in codiscreteWithin upperHalf, ψ z ≠ 0 :=
    (han.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected).resolve_left
      (fun hz => hψ₁ (hz hz₁))
  have hcodK : {z | ψ z ≠ 0} ∈ codiscreteWithin K :=
    hcod.filter_mono (Filter.codiscreteWithin_mono hKH)
  have hfinite := hK.finite_sdiff_of_mem_codiscreteWithin hcodK
  have heq : {z | z ∈ K ∧ ψ z = 0} = K \ {z | ψ z ≠ 0} := by
    ext z
    change (z ∈ K ∧ ψ z = 0) ↔ z ∈ K ∧ ¬ψ z ≠ 0
    simp only [not_not]
  change {z | z ∈ K ∧ ψ z = 0}.Finite
  rw [heq]
  exact hfinite

/-- Every actual continuous path has only finitely many distinct lifted
zeros in its trace, without any condition on its clock. -/
theorem native_quadratic_path_trace_zeros_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p, ∀ {a b : UpperHalfPlane} (C : Path a b),
      {z | z ∈ Set.range (fun t : unitInterval => (C t : ℂ)) ∧
        utm_liftQD (q : X → ℂ → ℂ) p z = 0}.Finite := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp a b C
  apply native_quadratic_lift_zeros_finite_on_compact R q hq hp
  · exact isCompact_range (UpperHalfPlane.continuous_coe.comp C.continuous)
  · rintro z ⟨t, rfl⟩
    exact (C t).im_pos

/-- The actual embedded horizontal loop in the carrier input has finitely
many zero times. The possible duplicate at time one is retained. -/
theorem native_horizontal_leaf_loop_zero_times_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p, ∀ {a : UpperHalfPlane} (C : Path a a),
      IsActualHorizontalLeafLoop (utm_liftQD (q : X → ℂ → ℂ) p) C →
      {t : unitInterval | utm_liftQD (q : X → ℂ → ℂ) p (C t : ℂ) = 0}.Finite := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp a C hC
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  have htrace := native_quadratic_path_trace_zeros_finite R q hq hp C
  have htimes : {t : unitInterval | t ∈ Ico (0 : unitInterval) 1 ∧
      ψ (C t : ℂ) = 0}.Finite := by
    apply Set.Finite.of_injOn (f := fun t : unitInterval => (C t : ℂ))
      (t := {z | z ∈ Set.range (fun t : unitInterval => (C t : ℂ)) ∧ ψ z = 0})
    · intro t ht
      exact ⟨⟨t, rfl⟩, ht.2⟩
    · intro s hs t ht heq
      exact hC.1 hs.1 ht.1 (UpperHalfPlane.coe_injective heq)
    · exact htrace
  apply (htimes.union (Set.finite_singleton (1 : unitInterval))).subset
  intro t ht
  by_cases h1 : t = 1
  · exact Or.inr h1
  · exact Or.inl ⟨⟨bot_le, lt_of_le_of_ne le_top h1⟩, ht⟩

end LowDimensionalTopology.Geometry.Teichmuller
