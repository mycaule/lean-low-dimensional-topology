module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticBoundedShorteningOfLiftMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeLiftedHorizontalArcShortest

/-!
# Bounded shortening of the original unit-horizontal trajectory arcs

The input is the existing unit-horizontal trajectory of the same original
quadratic differential, and the path is its literal `s26v_arc` restriction.
The existing exact length formula supplies finite native length. The actual
horizontal lift supplies global minimality at its fixed lifted endpoints.
Neither length finiteness nor global minimality is requested from the caller.

This does not assert finite native length for an arbitrary horizontal clock,
and it does not identify arbitrary quadratic segments with horizontal arcs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The same original unit-horizontal arcs satisfy the invariant shortening
inequality with one constant before every uniformization, trajectory, and
arc radius. Their finite length and fixed-lift shortestness are supplied by
the existing actual horizontal-trajectory theorems. -/
theorem native_unitHorizontalArc_boundedShortening
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X),
      ContinuousMap.Homotopic (f : C(X, X)) (ContinuousMap.id X) →
      ∃ M : ℝ, 0 < M ∧
        ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
          (p : UpperHalfPlane → X) (_hp : IsUniformization Γ p)
          (c : C(ℝ, X)), s26v_IsTraj (q : X → ℂ → ℂ) c →
          ∀ T : ℝ, 0 < T → ∀ (z₁ z₂ : UpperHalfPlane) (L : Path z₁ z₂),
            (∀ t, p (L t) = s26v_arc c T t) →
            phiLengthPathInv (q : X → ℂ → ℂ) (s26v_arc c T) ≤
              phiLengthPathInv (q : X → ℂ → ℂ) ((s26v_arc c T).map f.continuous) +
                ENNReal.ofReal M := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro f hhom
  obtain ⟨M, hM, hshort⟩ := native_quadratic_boundedShortening_of_fixedLiftMinimum R q hq f hhom
  refine ⟨M, hM, ?_⟩
  intro Γ p hp c hc T hT z₁ z₂ L hL
  let α := s26v_arc c T
  obtain ⟨hhorizontal, hlength⟩ := s26v_arc_props q.property hc hT
  have hfinite : phiLengthPath (q : X → ℂ → ℂ) α < ⊤ :=
    hlength.trans_lt ENNReal.ofReal_lt_top
  apply hshort Γ p hp (c (-T)) (c T) z₁ z₂ α L hL hfinite
  intro β hβH hβ0 hβ1
  let d : ℝ → ℂ := fun t => (L.extend t : ℂ)
  have hhorizontalLift : IsHorizontalArc (utm_liftQD (q : X → ℂ → ℂ) p) d 0 1 :=
    utm_horizontal_lift q.property hp α hhorizontal L.toContinuousMap hL
  have hcontinuous : ContinuousOn d (Icc 0 1) :=
    (utm_a_lift_continuous L.toContinuousMap).continuousOn
  have htrace : d '' Icc 0 1 ⊆ upperHalf := by
    rintro _ ⟨t, _ht, rfl⟩
    exact (L.extend t).im_pos
  have hβ0' : Tendsto β.toFun (𝓝[>] 0) (𝓝 (d 0)) := by
    simpa only [d, Path.extend_zero] using hβ0
  have hβ1' : Tendsto β.toFun (𝓝[<] 1) (𝓝 (d 1)) := by
    simpa only [d, Path.extend_one] using hβ1
  exact nativeLiftedHorizontalArc_shortest R q hq Γ p hp d 0 1 zero_lt_one
    hhorizontalLift hcontinuous htrace β hβH hβ0' hβ1'

end LowDimensionalTopology.Geometry.Teichmuller
