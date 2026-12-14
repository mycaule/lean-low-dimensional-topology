/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.LocalTrace
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PerpendicularBisectors
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric

/-! A curve having the actual local constant-speed distance law lifts into
one genuine complete hyperbolic line. No rectifiability certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Local genuine distance equalities give both arc nondegeneracy and one
complete supporting line, with the original real parameter retained. -/
theorem exists_hLine_of_locally_scaled_distance
    (f : ℝ → ℍ) (ell : ℝ) (hell : 0 < ell)
    (hlocal : ∀ x : ℝ, ∃ eps : ℝ, 0 < eps ∧
      ∀ s ∈ Ioo (x - eps) (x + eps), ∀ t ∈ Ioo (x - eps) (x + eps),
        dist (f s) (f t) = ell * |s - t|) :
    IsLocallyInjective f ∧ ∃ L : HalfPlaneLine, range f ⊆ L.carrier := by
  have hinj : IsLocallyInjective f := by
    intro x
    obtain ⟨eps, heps, hd⟩ := hlocal x
    refine ⟨Ioo (x - eps) (x + eps), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
    intro s hs t ht he
    have hdist := hd s hs t ht
    rw [he, dist_self] at hdist
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hdist.symm).resolve_left hell.ne'))
  refine ⟨hinj, ?_⟩
  obtain ⟨S, hS, htrace⟩ := exists_hLine_containing_range_of_locally_geodesic_arcs hinj (by
    intro x
    obtain ⟨eps, heps, hd⟩ := hlocal x
    let l := x - eps / 2
    let r := x + eps / 2
    have hl : l ∈ Ioo (x - eps) (x + eps) := by dsimp [l]; constructor <;> linarith
    have hr : r ∈ Ioo (x - eps) (x + eps) := by dsimp [r]; constructor <;> linarith
    have hlx : l < x := by dsimp [l]; linarith
    have hxr : x < r := by dsimp [r]; linarith
    have hlr : l < r := hlx.trans hxr
    have hne : f l ≠ f r := by
      intro he
      have hh := hd l hl r hr
      rw [he, dist_self] at hh
      have hp : 0 < ell * |l - r| := mul_pos hell (abs_pos.mpr (sub_ne_zero.mpr hlr.ne))
      linarith
    obtain ⟨L, hlL, hrL⟩ := exists_halfPlaneLine_through (f l) (f r) hne
    refine ⟨L.carrier, L.isHLine, ?_⟩
    filter_upwards [Ioo_mem_nhds hlx hxr] with u hu
    have hu' : u ∈ Ioo (x - eps) (x + eps) := ⟨hl.1.trans hu.1, hu.2.trans hr.2⟩
    apply L.closedHSegment_subset hne hlL hrL
    apply mem_closedHSegment_of_dist_triangle_eq hne
    rw [hd l hl u hu', hd u hu' r hr, hd l hl r hr,
      abs_of_neg (sub_neg.mpr hu.1), abs_of_neg (sub_neg.mpr hu.2),
      abs_of_neg (sub_neg.mpr hlr)]
    ring)
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hS
  exact ⟨L, hL ▸ htrace⟩

/-- A continuous lift of a genuine local metric geodesic has the same local
constant-speed distance law in the native half-plane. -/
theorem HyperbolicSurfaceModel.lift_locally_scaled_distance
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (α : ℝ → X) (f : C(ℝ, ℍ))
    (hproj : ∀ t : ℝ, M.halfPlaneCover (f t) = α t)
    (ell : ℝ)
    (hlocal : ∀ x : ℝ, ∃ eps : ℝ, 0 < eps ∧
      ∀ s ∈ Ioo (x - eps) (x + eps), ∀ t ∈ Ioo (x - eps) (x + eps),
        M.distance (α s) (α t) = ell * |s - t|) :
    ∀ x : ℝ, ∃ eps : ℝ, 0 < eps ∧
      ∀ s ∈ Ioo (x - eps) (x + eps), ∀ t ∈ Ioo (x - eps) (x + eps),
        dist (f s) (f t) = ell * |s - t| := by
  intro x
  obtain ⟨eps, heps, hd⟩ := hlocal x
  obtain ⟨r, hr, hdist⟩ := M.exists_halfPlaneCover_isometryOn_ball (f x)
  have hevent := f.continuous.continuousAt.eventually (Metric.ball_mem_nhds (f x) hr)
  obtain ⟨l, u, ⟨hlx, hxu⟩, hsub⟩ := hevent.exists_Ioo_subset
  let δ := min eps (min (x - l) (u - x))
  have hδ : 0 < δ := lt_min heps (lt_min (by linarith) (by linarith))
  have hmem (t : ℝ) (ht : t ∈ Ioo (x - δ) (x + δ)) :
      t ∈ Ioo (x - eps) (x + eps) ∧ f t ∈ Metric.ball (f x) r := by
    have h₀ : δ ≤ eps := min_le_left _ _
    have h₁ : δ ≤ x - l := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : δ ≤ u - x := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht
  rw [← hdist _ (hmem s hs).2 _ (hmem t ht).2, hproj, hproj]
  exact hd s (hmem s hs).1 t (hmem t ht).1

end LowDimensionalTopology.Geometry.Surfaces
