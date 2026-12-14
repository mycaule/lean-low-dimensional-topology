/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LiftedSegmentMultiplicity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteGeodesicFillingGraph

/-! Length estimate for the lift of one full original closed geodesic over a compact set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}
open MeasureTheory

theorem OriginalClosedGeodesic.projected_period_isometric (q : OriginalClosedGeodesic M) :
    ∃ (γ : ℝ → ℍ) (a b : ℝ), Isometry γ ∧ b - a = q.length.toReal ∧
      M.halfPlaneCover '' (γ '' Icc a b) = range q.curve := by
  obtain ⟨γ, κ, hγ, hc, hκ, hproj, hper⟩ := q.exists_actual_arclength_coordinate
  refine ⟨γ, κ 0, κ 1, hγ.1, ?_, ?_⟩
  · have h := hper 0
    rw [zero_add] at h
    linarith
  have hi : κ '' Icc 0 1 = Icc (κ 0) (κ 1) := hc.image_Icc_of_strictMono hκ
  rw [← hi, ← image_comp, ← image_comp]
  have he : (M.halfPlaneCover ∘ γ) ∘ κ = q.curve := funext hproj
  rw [he]
  simpa using q.periodic.image_Icc zero_lt_one 0

theorem OriginalClosedGeodesic.lifted_trace_volume_le (q : OriginalClosedGeodesic M)
    (K U : Set ℍ) (hK : IsCompact K) (hU : MeasurableSet U) (hUK : U ⊆ K)
    (hm : ∀ x, (U ∩ M.halfPlaneCover ⁻¹' {x}).encard ≤ 2)
    (f : ℍ → ℝ) (hf : LipschitzWith 1 f) :
    volume (f '' (U ∩ M.halfPlaneCover ⁻¹' range q.curve)) ≤ 2 * q.length := by
  obtain ⟨γ, a, b, hγ, hl, he⟩ := q.projected_period_isometric
  have h := M.projected_segment_volume_le K U hK hU hUK hm f hf γ hγ
    (Icc a b) isCompact_Icc
  rw [he, Real.volume_Icc, hl] at h
  exact h.trans (mul_le_mul_right ENNReal.ofReal_toReal_le _)

theorem HyperbolicSurfaceModel.finite_compact_lift_fiber
    (M : HyperbolicSurfaceModel R) (K : Set ℍ) (hK : IsCompact K) (x : X) :
    (K ∩ M.halfPlaneCover ⁻¹' {x}).Finite := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨z, hz⟩ := hp.2.2.1 x
  have hfin := (LiZhongQC.s30b_locallyFinite (LiZhongQC.utm_x2_isFuchsian hp)
    (isCompact_singleton (x := z))).finite_nonempty_inter_compact hK
  apply (hfin.image fun g : Γ => g.val • z).subset
  rintro y ⟨hy, hy'⟩
  obtain ⟨g, hg, he⟩ := (hp.2.2.2 z y).mp (hz.trans (show M.halfPlaneCover y = x from hy').symm)
  exact ⟨⟨g, hg⟩, ⟨y, ⟨z, rfl, he⟩, hy⟩, he⟩

end LowDimensionalTopology.Geometry.Surfaces
