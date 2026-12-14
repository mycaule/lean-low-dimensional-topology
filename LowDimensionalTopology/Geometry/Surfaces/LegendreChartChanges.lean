/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreAffineCharts

/-! Analytic changes between the two affine patches of the compact cubic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


abbrev Cmp (l : LegendreParameter) := LegendreCompactCurve l
abbrev Map (l : LegendreParameter) := Cmp l ≃ₜ Cmp l

variable {l : LegendreParameter}

/-- Reciprocal affine description, with the ramification point at infinity. -/
structure Reciprocal (l : LegendreParameter) where
  j : Map l
  inv : Function.Involutive j
  zero : ∀ a : LegendreAffineCurve l, Z a = 0 → j ↑a = OnePoint.infty
  coe : ∀ a : LegendreAffineCurve l, Z a ≠ 0 →
    ∃ b : LegendreAffineCurve l, j ↑a = ↑b ∧ Z b = l.val / Z a ∧ W b = l.val * W a / Z a ^ 2

def inc (l : LegendreParameter) : OpenPartialHomeomorph (LegendreAffineCurve l) (Cmp l) := by
  letI : Nonempty (LegendreAffineCurve l) := ⟨⟨(0,0), by simp⟩⟩
  exact OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _

@[simp] theorem inc_apply (a : LegendreAffineCurve l) : inc l a = ↑a := rfl

@[simp] theorem inc_symm (a : LegendreAffineCurve l) : (inc l).symm ↑a = a :=
  (inc l).left_inv (by simp [inc])

def chart (r : Map l) (e : AffChart l) : OpenPartialHomeomorph (Cmp l) ℂ :=
  r.toOpenPartialHomeomorph.trans ((inc l).symm.trans e)

theorem chart_source {r : Map l} {e : AffChart l} {p : Cmp l} :
    p ∈ (chart r e).source ↔ ∃ a ∈ e.source, r p = ↑a := by
  change p ∈ univ ∧ r p ∈ (inc l).target ∧ (inc l).symm (r p) ∈ e.source ↔ _
  have ht : (inc l).target = range OnePoint.some := by simp [inc]
  rw [ht]
  constructor
  · rintro ⟨_, ⟨a, ha⟩, h⟩
    change (a : Cmp l) = r p at ha
    rw [← ha, inc_symm] at h
    exact ⟨a, h, ha.symm⟩
  · rintro ⟨a, h, ha⟩
    rw [ha, inc_symm]
    exact ⟨mem_univ _, ⟨a, rfl⟩, h⟩

theorem chart_symm (r : Map l) (e : AffChart l) (z : ℂ) :
    (chart r e).symm z = r.symm ↑(e.symm z) := rfl

theorem chart_apply (r : Map l) (e : AffChart l) (p : Cmp l) :
    chart r e p = e ((inc l).symm (r p)) := rfl

def patch (r : Map l) (v : LegendreAffineCurve l → ℂ) (p : Cmp l) :=
  v ((inc l).symm (r p))

variable (J : Reciprocal l) {r s : Map l}

theorem reciprocal_change (hr : r = 1 ∨ r = J.j) (hs : s = 1 ∨ s = J.j) :
    (∀ p, s (r.symm p) = p) ∨ (∀ p, s (r.symm p) = J.j p) := by
  have hi (p : Cmp l) : J.j.symm p = J.j p :=
    J.j.injective ((J.j.apply_symm_apply _).trans (J.inv _).symm)
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact Or.inl fun _ => rfl
  · exact Or.inr fun _ => rfl
  · exact Or.inr hi
  · exact Or.inl J.j.apply_symm_apply

theorem patch_analytic (hr : r = 1 ∨ r = J.j) (hs : s = 1 ∨ s = J.j)
    {e : AffChart l} (he : Good e) {z : ℂ} (hz : z ∈ (chart r e).target)
    (hfin : s ((chart r e).symm z) ≠ OnePoint.infty) :
    AnalyticAt ℂ (patch s Z ∘ (chart r e).symm) z ∧
      AnalyticAt ℂ (patch s W ∘ (chart r e).symm) z := by
  obtain ⟨hx, hy⟩ := he.2 z hz.1.1
  rcases reciprocal_change J hr hs with h | h
  · simpa only [Function.comp_def, patch, chart_symm, h, inc_symm] using And.intro hx hy
  have hn : Z (e.symm z) ≠ 0 := fun heq => hfin ((h _).trans (J.zero _ heq))
  have hh : ∀ᶠ t in 𝓝 z,
      patch s Z ((chart r e).symm t) = l.val / Z (e.symm t) ∧
      patch s W ((chart r e).symm t) = l.val * W (e.symm t) / Z (e.symm t)^2 := by
    filter_upwards [hx.continuousAt.eventually_ne hn] with t ht
    obtain ⟨b, hb, h1, h2⟩ := J.coe (e.symm t) ht
    simp only [patch, chart_symm, h, hb, inc_symm, h1, h2, and_self]
  exact ⟨(analyticAt_const.div hx hn).congr (hh.mono fun _ t => t.1.symm),
    ((analyticAt_const.mul hy).div (hx.pow 2) (pow_ne_zero 2 hn)).congr (hh.mono fun _ t => t.2.symm)⟩

end LowDimensionalTopology.Geometry.Surfaces.Legendre
