/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexLengthMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicArcs
public import Mathlib.Topology.Order.Compact

/-! Compact endpoint sets and an actual convex full covering preimage
produce an original C1 geodesic arc minimizing against every original
rectifiable competitor. The true nearest fibers rule out projected loops.
Strict interior and regular orthogonal boundary germs are separate steps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R)

/-- A projected native segment which realizes the actual endpoint distance
has no repeated original point. -/
private theorem nearest_geodesic_segment_projection_injective
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) (s t : ℝ) (hst : s < t)
    (hd : M.distance (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ t)) = t - s) :
    InjOn M.halfPlaneCover (closedHSegment (γ s) (γ t)) := by
  let := M.metricSpace
  have hordered (a : ℝ) (ha : a ∈ Icc s t) (b : ℝ) (hb : b ∈ Icc s t)
      (hab : a ≤ b) (he : M.halfPlaneCover (γ a) = M.halfPlaneCover (γ b)) : a = b := by
    have h0 : dist (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ a)) ≤ a - s := by
      change M.distance (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ a)) ≤ a - s
      have hh := M.distance_halfPlaneCover_le (γ s) (γ a)
      rw [hγ.1.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha.1), neg_sub] at hh
      exact hh
    have h1 : dist (M.halfPlaneCover (γ b)) (M.halfPlaneCover (γ t)) ≤ t - b := by
      change M.distance (M.halfPlaneCover (γ b)) (M.halfPlaneCover (γ t)) ≤ t - b
      have hh := M.distance_halfPlaneCover_le (γ b) (γ t)
      rw [hγ.1.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb.2), neg_sub] at hh
      exact hh
    have hh : t - s ≤ (a - s) + (t - b) := by
      calc
        t - s = dist (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ t)) := hd.symm
        _ ≤ dist (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ a)) +
            dist (M.halfPlaneCover (γ a)) (M.halfPlaneCover (γ t)) := dist_triangle _ _ _
        _ = dist (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ a)) +
            dist (M.halfPlaneCover (γ b)) (M.halfPlaneCover (γ t)) := by rw [he]
        _ ≤ (a - s) + (t - b) := add_le_add h0 h1
    exact le_antisymm hab (by linarith)
  rw [closedHSegment_eq_image_Icc hγ hst]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
  apply congrArg γ
  rcases le_total a b with hab | hba
  · exact hordered a ha b hb hab he
  · exact (hordered b hb a ha hba he.symm).symm

/-- Actual nearest covering fibers and convexity produce a true original
C1 geodesic arc realizing the original distance, inside the same region. -/
theorem HyperbolicSurfaceModel.exists_c1_geodesicArc_length_eq_distance_mem
    (Q : Set X) (hQ : HConvex (M.halfPlaneCover ⁻¹' Q))
    (x y : Q) (hxy : x.val ≠ y.val) :
    ∃ p : HyperbolicSurfaceC1CurvePiece M,
      p.curve 0 = x.val ∧ p.curve 1 = y.val ∧
      p.length = M.distance x.val y.val ∧ range p.curve ⊆ Q ∧ IsOriginalGeodesicArc M p.curve := by
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x.val
  obtain ⟨v, hv, hd⟩ := M.exists_distance_realizing_halfPlane_lift u y.val
  have huv : u ≠ v := by intro he; exact hxy (hu.symm.trans ((congrArg M.halfPlaneCover he).trans hv))
  obtain ⟨_a, _b, γ, s, t, _ha, _hb, _hab, hγiso, hline, hst, hs, ht, _hrest⟩ :=
    exists_ordered_geodesic_distance_crossRatio u v huv
  have hγ : IsHGeodesicParam γ := ⟨hγiso, hline⟩
  have hdist : M.distance x.val y.val = t - s := by
    rw [← hu, hd, ← hs, ← ht, hγiso.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hst.le), neg_sub]
  have hprojDist : M.distance (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ t)) = t - s := by
    rwa [hs, ht, hu, hv]
  obtain ⟨p, hp, hlen, harc⟩ := M.exists_projected_geodesic_c1_arc hγ s t hst
    (nearest_geodesic_segment_projection_injective M hγ s t hst hprojDist)
  have hp0 : p.curve 0 = x.val := by simpa only [Set.Icc.coe_zero, mul_zero, add_zero, hs, hu] using hp 0
  have hp1 : p.curve 1 = y.val := by
    have he : s + (t - s) = t := by ring
    simpa only [Set.Icc.coe_one, mul_one, he, ht, hv] using hp 1
  refine ⟨p, hp0, hp1, hlen.trans hdist.symm, ?_, harc⟩
  rintro _ ⟨a, rfl⟩
  rw [hp a]
  apply hQ u (show M.halfPlaneCover u ∈ Q from hu.symm ▸ x.property)
    v (show M.halfPlaneCover v ∈ Q from hv.symm ▸ y.property)
  rw [← hs, ← ht, closedHSegment_eq_image_Icc hγ hst]
  refine ⟨s + (t - s) * (a : ℝ), ?_, rfl⟩
  have hlo := mul_nonneg (sub_nonneg.mpr hst.le) a.property.1
  have hhi := mul_le_of_le_one_right (sub_nonneg.mpr hst.le) a.property.2
  constructor <;> linarith

/-- Two disjoint nonempty compact subsets of a region with a genuine
convex full lift admit an actual globally shortest original C1 geodesic
arc. Its minimum quantifies over every original rectifiable competitor. -/
theorem HyperbolicSurfaceModel.exists_shortest_c1_geodesicArc_between_compact_sets
    (Q : Set X) (hQ : HConvex (M.halfPlaneCover ⁻¹' Q))
    (A B : Set X) (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB : Disjoint A B)
    (hAQ : A ⊆ Q) (hBQ : B ⊆ Q) :
    ∃ p : HyperbolicSurfaceC1CurvePiece M,
      p.curve 0 ∈ A ∧ p.curve 1 ∈ B ∧ range p.curve ⊆ Q ∧ IsOriginalGeodesicArc M p.curve ∧
      (∀ a ∈ A, ∀ b ∈ B, p.length ≤ M.distance a b) ∧
      ∀ c : RiemannSurfaceRectifiableCurvePiece R,
        range c.curve ⊆ Q → c.curve 0 ∈ A → c.curve 1 ∈ B →
          ENNReal.ofReal p.length ≤ M.rectifiableCurveLength c := by
  let := M.metricSpace
  obtain ⟨z, hz, hmin⟩ := (hA.prod hB).exists_isMinOn (hAne.prod hBne)
    (f := fun z : X × X => dist z.1 z.2) (continuous_fst.dist continuous_snd).continuousOn
  let x : Q := ⟨z.1, hAQ hz.1⟩
  let y : Q := ⟨z.2, hBQ hz.2⟩
  have hxy : x.val ≠ y.val := by
    intro he
    change z.1 = z.2 at he
    exact disjoint_left.mp hAB hz.1 (he.symm ▸ hz.2)
  obtain ⟨p, hp0, hp1, hlen, hpQ, harc⟩ := M.exists_c1_geodesicArc_length_eq_distance_mem Q hQ x y hxy
  have hdist (a : X) (ha : a ∈ A) (b : X) (hb : b ∈ B) : p.length ≤ M.distance a b := by
    rw [hlen]
    have hm : dist z.1 z.2 ≤ dist a b := (isMinOn_iff.mp hmin) (a, b) ⟨ha, hb⟩
    exact hm
  have hpA : p.curve 0 ∈ A := by rw [hp0]; exact hz.1
  have hpB : p.curve 1 ∈ B := by rw [hp1]; exact hz.2
  refine ⟨p, hpA, hpB, hpQ, harc, hdist, ?_⟩
  intro c _hcQ hcA hcB
  exact (ENNReal.ofReal_le_ofReal (hdist _ hcA _ hcB)).trans (M.ofReal_distance_le_rectifiableCurveLength c)

end LowDimensionalTopology.Geometry.Surfaces
