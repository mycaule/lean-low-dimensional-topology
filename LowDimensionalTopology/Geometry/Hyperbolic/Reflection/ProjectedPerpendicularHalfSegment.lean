/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPerpendicularReflection
public import Mathlib.Algebra.Field.Periodic

/-! The two actual perpendicular mirrors give a genuine full period on
their common axis. Every projected point therefore comes from their true
closed half-segment, possibly followed by the same quotient involution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Two actual perpendicular mirrors covering the same involution reduce
every projected axis point to their genuine closed foot-to-foot half-segment,
possibly followed by that same involution. The period is derived from the
actual two reflections and no cyclic orbit representative is assumed. -/
theorem HalfPlaneLine.projected_mem_half_segment_or_reflection
    {X : Type} (π : ℍ → X) (J : X → X) (hJ : Function.Involutive J)
    (L S T : HalfPlaneLine) (a b : ℍ) (hab : a ≠ b)
    (ha : S.OrthogonalAt L a) (hb : T.OrthogonalAt L b)
    (hS : ∀ w : ℍ, π (S.reflection w) = J (π w))
    (hT : ∀ w : ℍ, π (T.reflection w) = J (π w))
    (u : ℍ) (hu : u ∈ L.carrier) :
    ∃ v ∈ closedHSegment a b, π v = π u ∨ π v = J (π u) := by
  obtain ⟨_c, _d, γ, s, t, _hc, _hd, _hcd, hγ, hline, hst, hs, ht, _hrest⟩ :=
    exists_ordered_geodesic_distance_crossRatio a b hab
  have hparam : IsHGeodesicParam γ := ⟨hγ, hline⟩
  obtain ⟨K, hK⟩ := exists_halfPlaneLine_of_isHLine hline
  have hKL : K = L := by
    apply K.eq_of_two_points L hab
    · rw [hK, ← hs]
      exact mem_range_self s
    · rw [hK, ← ht]
      exact mem_range_self t
    · exact ha.2.1
    · exact hb.2.1
  have hrange : range γ = L.carrier := hK.symm.trans (congrArg HalfPlaneLine.carrier hKL)
  have hSa : S.OrthogonalAt L (γ s) := hs.symm ▸ ha
  have hTb : T.OrthogonalAt L (γ t) := ht.symm ▸ hb
  have hσS (w : ℝ) : S.reflection (γ w) = γ (2 * s - w) :=
    S.reflection_geodesic_parameter_of_orthogonalAt L hparam hrange s hSa w
  have hσT (w : ℝ) : T.reflection (γ w) = γ (2 * t - w) :=
    T.reflection_geodesic_parameter_of_orthogonalAt L hparam hrange t hTb w
  let F : ℝ → X := fun w => π (γ w)
  have hperiod : Function.Periodic F (2 * (t - s)) := by
    intro w
    calc
      F (w + 2 * (t - s)) = π (T.reflection (S.reflection (γ w))) := by
        rw [hσS, hσT]
        exact congrArg (fun y : ℝ => π (γ y)) (by ring)
      _ = J (J (F w)) := by rw [hT, hS]
      _ = F w := hJ (F w)
  obtain ⟨w, hw⟩ : u ∈ range γ := hrange.symm ▸ hu
  obtain ⟨v, hv, he⟩ := hperiod.exists_mem_Ico (by linarith : 0 < 2 * (t - s)) w s
  by_cases hvt : v ≤ t
  · refine ⟨γ v, ?_, Or.inl ?_⟩
    · rw [← hs, ← ht, closedHSegment_eq_image_Icc hparam hst]
      exact ⟨v, ⟨hv.1, hvt⟩, rfl⟩
    · exact he.symm.trans (congrArg π hw)
  · refine ⟨γ (2 * t - v), ?_, Or.inr ?_⟩
    · rw [← hs, ← ht, closedHSegment_eq_image_Icc hparam hst]
      exact ⟨2 * t - v, ⟨by linarith [hv.2], by linarith⟩, rfl⟩
    · calc
        π (γ (2 * t - v)) = π (T.reflection (γ v)) := congrArg π (hσT v).symm
        _ = J (π (γ v)) := hT _
        _ = J (π u) := congrArg J (he.symm.trans (congrArg π hw))

end LowDimensionalTopology.Geometry.Hyperbolic
