/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompactShortestArc
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompactShortestArc
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength

/-! Actual shortest original arcs with their full native segment trace.
The nearest pair and nearest covering fibers are constructed, so the native
segment and all-competitor minimum are conclusions rather than certificates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}

/-- Compact disjoint endpoint sets in a region with convex full lift give
an actual original C1 geodesic arc with its literal complete native trace.
The native endpoint distance is minimal against all legal endpoint pairs,
and its original length is minimal against all rectifiable competitors. -/
theorem HyperbolicSurfaceModel.exists_shortest_c1_arc_native_trace
    (M : HyperbolicSurfaceModel R)
    (Q : Set X) (hQ : HConvex (M.halfPlaneCover ⁻¹' Q))
    (A B : Set X) (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB : Disjoint A B)
    (hAQ : A ⊆ Q) (hBQ : B ⊆ Q) :
    ∃ (u v : ℍ) (p : HyperbolicSurfaceC1CurvePiece M),
      u ≠ v ∧ p.curve 0 = M.halfPlaneCover u ∧ p.curve 1 = M.halfPlaneCover v ∧
      p.curve 0 ∈ A ∧ p.curve 1 ∈ B ∧
      range p.curve = M.halfPlaneCover '' closedHSegment u v ∧
      range p.curve ⊆ Q ∧ IsOriginalGeodesicArc M p.curve ∧
      p.length = dist u v ∧
      (∀ a ∈ A, ∀ b ∈ B, dist u v ≤ M.distance a b) ∧
      ∀ c : RiemannSurfaceRectifiableCurvePiece R,
        range c.curve ⊆ Q → c.curve 0 ∈ A → c.curve 1 ∈ B →
          ENNReal.ofReal p.length ≤ M.rectifiableCurveLength c := by
  let := M.metricSpace
  obtain ⟨z, hz, hmin⟩ := (hA.prod hB).exists_isMinOn (hAne.prod hBne)
    (f := fun z : X × X => dist z.1 z.2)
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective z.1
  obtain ⟨v, hv, hd⟩ := M.exists_distance_realizing_halfPlane_lift u z.2
  have huv : u ≠ v := by
    intro he
    have hxy : z.1 = z.2 := hu.symm.trans ((congrArg M.halfPlaneCover he).trans hv)
    exact disjoint_left.mp hAB hz.1 (hxy.symm ▸ hz.2)
  obtain ⟨_a, _b, γ, s, t, _ha, _hb, _hab, hγiso, hline, hst, hs, ht, _hrest⟩ :=
    exists_ordered_geodesic_distance_crossRatio u v huv
  have hγ : IsHGeodesicParam γ := ⟨hγiso, hline⟩
  have hdist : dist u v = t - s := by
    rw [← hs, ← ht, hγiso.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hst.le), neg_sub]
  have hprojDist : M.distance (M.halfPlaneCover (γ s)) (M.halfPlaneCover (γ t)) =
      t - s := by
    rw [hs, ht, hv, hd, hdist]
  obtain ⟨p, hp, hlen, harc⟩ := M.exists_projected_geodesic_c1_arc hγ s t hst
    (nearest_geodesic_segment_projection_injective M hγ s t hst hprojDist)
  have hp0 : p.curve 0 = M.halfPlaneCover u := by
    simpa only [Set.Icc.coe_zero, mul_zero, add_zero, hs] using hp 0
  have hp1 : p.curve 1 = M.halfPlaneCover v := by
    have he : s + (t - s) = t := by ring
    simpa only [Set.Icc.coe_one, mul_one, he, ht] using hp 1
  have htime : range (fun a : I => s + (t - s) * (a : ℝ)) = Icc s t := by
    calc
      _ = range (Subtype.val ∘ (iccHomeoI s t hst).symm) := by
        congr 1
        funext a
        simp only [Function.comp_apply, iccHomeoI_symm_apply_coe]
        ring
      _ = range (Subtype.val : Icc s t → ℝ) :=
        (iccHomeoI s t hst).symm.surjective.range_comp _
      _ = Icc s t := Subtype.range_val
  have htrace : range p.curve = M.halfPlaneCover '' closedHSegment u v := by
    have hf : (p.curve : I → X) =
        M.halfPlaneCover ∘ γ ∘ (fun a : I => s + (t - s) * (a : ℝ)) := funext hp
    rw [hf, range_comp, range_comp, htime, ← hs, ← ht,
      closedHSegment_eq_image_Icc hγ hst]
  have hpQ : range p.curve ⊆ Q := by
    rw [htrace]
    rintro _ ⟨w, hw, rfl⟩
    exact hQ u (show M.halfPlaneCover u ∈ Q from hu.symm ▸ hAQ hz.1)
      v (show M.halfPlaneCover v ∈ Q from hv.symm ▸ hBQ hz.2) hw
  have hnear (a : X) (ha : a ∈ A) (b : X) (hb : b ∈ B) :
      dist u v ≤ M.distance a b := by
    rw [← hd, hu]
    exact (isMinOn_iff.mp hmin) (a, b) ⟨ha, hb⟩
  have hplen : p.length = dist u v := hlen.trans hdist.symm
  refine ⟨u, v, p, huv, hp0, hp1, hp0.symm ▸ hu.symm ▸ hz.1,
    hp1.symm ▸ hv.symm ▸ hz.2, htrace, hpQ, harc, hplen, hnear, ?_⟩
  intro c _hcQ hcA hcB
  rw [hplen]
  exact (ENNReal.ofReal_le_ofReal (hnear _ hcA _ hcB)).trans
    (M.ofReal_distance_le_rectifiableCurveLength c)

/-- Every specified lift of a point of an original closed geodesic lies
on an actual complete native line projecting onto that same full cuff.
The line is obtained by a deck translate of its full-period axis. -/
theorem OriginalClosedGeodesic.exists_complete_line_through_lift
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (u : ℍ) (hu : M.halfPlaneCover u ∈ range q.curve) :
    ∃ L : HalfPlaneLine, u ∈ L.carrier ∧
      range q.curve = M.halfPlaneCover '' L.carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, _f, _hf, _hperiod, _haxis⟩ :=
    q.exists_actual_hyperbolic_axis_lift hp
  have htrace := q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  rw [htrace] at hu
  obtain ⟨w, hw, hwu⟩ := hu
  obtain ⟨g, hg, hgw⟩ := (hp.2.2.2 w u).mp hwu
  let L := (hHyperbolicAxis A hA ht).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ g)
  have hL : L.carrier = (g • · : ℍ → ℍ) '' (hHyperbolicAxis A hA ht).carrier :=
    (hHyperbolicAxis A hA ht).realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ g)
  refine ⟨L, ?_, ?_⟩
  · rw [hL]
    exact ⟨w, hw, hgw⟩
  · rw [hL, image_image]
    have he : (fun w : ℍ => M.halfPlaneCover (g • w)) = M.halfPlaneCover :=
      funext ((hΓ g).mp hg)
    simpa only [he] using htrace

end LowDimensionalTopology.Geometry.Surfaces
