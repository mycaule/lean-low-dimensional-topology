/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreChartChanges

/-! The compact analytic Legendre cubic on its given one-point compactification. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


variable {l : LegendreParameter} (J : Reciprocal l)

def InAtlas (d : OpenPartialHomeomorph (Cmp l) ℂ) : Prop :=
  ∃ r : Map l, (r = 1 ∨ r = J.j) ∧ ∃ e : AffChart l, Good e ∧ d = chart r e

theorem inAtlas_cover (p : Cmp l) : ∃ e, InAtlas J e ∧ p ∈ e.source := by
  have hr : ∃ r : Map l, (r = 1 ∨ r = J.j) ∧ r p ≠ OnePoint.infty := by
    by_cases h : p = OnePoint.infty
    · let a : LegendreAffineCurve l := ⟨(0, 0), by simp⟩
      refine ⟨J.j, Or.inr rfl, ?_⟩
      rw [h, ← J.zero a rfl, J.inv, J.zero a rfl]
      exact OnePoint.coe_ne_infty _
    · exact ⟨1, Or.inl rfl, h⟩
  obtain ⟨r, hr, hfin⟩ := hr
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hfin
  by_cases hw : W a = 0
  · obtain ⟨e, he, hg, _⟩ := w_chart a hw
    exact ⟨_, ⟨r, hr, e, hg, rfl⟩, chart_source.mpr ⟨a, he, ha.symm⟩⟩
  · obtain ⟨e, he, hg, _⟩ := z_chart a hw
    exact ⟨_, ⟨r, hr, e, hg, rfl⟩, chart_source.mpr ⟨a, he, ha.symm⟩⟩

def atlas : RiemannAtlas (Cmp l) where
  charts := {e | InAtlas J e}
  cover := inAtlas_cover J
  compatible := by
    rintro _ ⟨r, hr, e, he, rfl⟩ _ ⟨s, hs, d, hd, rfl⟩ z hz
    obtain ⟨a, _, ha⟩ := chart_source.mp (show (chart r e).symm z ∈ (chart s d).source from hz.2)
    obtain ⟨h1, h2⟩ := patch_analytic J hr hs he hz.1 (ha ▸ OnePoint.coe_ne_infty a)
    change AnalyticAt ℂ (patch s (⇑d) ∘ (chart r e).symm) z
    rcases hd.1 with h|h
    · rw [h]; exact h1
    · rw [h]; exact h2

theorem affine_closed (l : LegendreParameter) :
    IsClosed {zw : ℂ × ℂ | zw.2 ^ 2 = zw.1 * (zw.1 - 1) * (zw.1 - l.val)} :=
  isClosed_eq (by fun_prop) (by fun_prop)

def surface : ClosedRiemannSurface (Cmp l) := by
  letI : LocallyCompactSpace (LegendreAffineCurve l) := (affine_closed l).locallyCompactSpace
  exact { toRiemannAtlas := atlas J
          t2Space := inferInstance
          connectedSpace := connectedSpace l
          compactSpace := inferInstance }

variable {r : Map l} {p : Cmp l}

theorem patch_mdiff (hr : r = 1 ∨ r = J.j) (hp : r p ≠ OnePoint.infty) :
    let := (atlas J).toChartedSpace
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (patch r Z) p ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (patch r W) p := by
  let := (atlas J).toChartedSpace
  let := (atlas J).isManifold
  obtain ⟨d, hd, hd'⟩ := (atlas J).cover p
  have ha : AnalyticAt ℂ (patch r Z ∘ d.symm) (d p) ∧
      AnalyticAt ℂ (patch r W ∘ d.symm) (d p) := by
    obtain ⟨s, hs, e, he, rfl⟩ := hd
    exact patch_analytic J hs hr he ((chart s e).map_source hd') (by rwa [OpenPartialHomeomorph.left_inv _ hd'])
  have aux (F : Cmp l → ℂ) (h : AnalyticAt ℂ (F ∘ d.symm) (d p)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F p := by
    have hdif := mdifferentiableAt_iff_differentiableAt.mpr h.differentiableAt
    apply (hdif.comp p (mdifferentiableAt_atlas (e := d) (I := 𝓘(ℂ)) hd hd')).congr_of_eventuallyEq
    filter_upwards [d.open_source.mem_nhds hd'] with y hy
    exact congrArg F (d.left_inv hy).symm
  exact ⟨aux _ ha.1, aux _ ha.2⟩

end LowDimensionalTopology.Geometry.Surfaces.Legendre
