/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreRegularDifferential
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicOneFormLocalCharts

/-! Analytic and nowhere-zero chart expressions for the full differential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


variable {l : LegendreParameter} (J : Reciprocal l)

def HasGerm (p : Cmp l) :
    let := (atlas J).toChartedSpace
    (T : ∀ y : Cmp l, TangentSpace 𝓘(ℂ) y →L[ℂ] ℂ) → Prop := by
  let := (atlas J).toChartedSpace
  exact fun T => ∃ e ∈ (atlas J).charts, p ∈ e.source ∧ ∃ g : ℂ → ℂ,
    AnalyticAt ℂ g (e p) ∧ g (e p) ≠ 0 ∧ ∀ᶠ y in 𝓝 p, T y = g (e y) • d (⇑e) y

theorem hasGerm_local {r : Map l} (hr : r = 1 ∨ r = J.j) {p : Cmp l}
    (hp : r p ≠ OnePoint.infty) : HasGerm J p (localForm J r) := by
  let := (atlas J).toChartedSpace
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have he (F : LegendreAffineCurve l → ℂ) : patch r F p = F a := patch_apply ha.symm F
  by_cases hwa : W a = 0
  · obtain ⟨e, hsrc, hgood, hw⟩ := w_chart a hwa
    let b := chart r e
    have hb : p ∈ b.source := chart_source.mpr ⟨a, hsrc, ha.symm⟩
    have hb' : ⇑b = patch r W := by
      funext y
      rw [show b = chart r e from rfl, chart_apply, hw]
      rfl
    have hZ := (patch_analytic J hr hr hgood (show b p ∈ b.target from b.map_source hb)
      (by change r (b.symm (b p)) ≠ OnePoint.infty; rwa [b.left_inv hb])).1
    let G (z : ℂ) := slope l (patch r Z (b.symm z))
    have han : AnalyticAt ℂ G (b p) := by
      change AnalyticAt ℂ (slope l ∘ (patch r Z ∘ b.symm)) (b p)
      exact (show AnalyticAt ℂ (slope l) _ by unfold slope; fun_prop).comp hZ
    have hn : G (b p) ≠ 0 := by
      unfold G
      rw [b.left_inv hb, he]
      exact slope_ne_zero _ hwa
    refine ⟨b, ⟨r, hr, e, hgood, rfl⟩, hb, fun z => 2 / G z, analyticAt_const.div han hn,
      div_ne_zero (by norm_num) hn, ?_⟩
    filter_upwards [b.open_source.mem_nhds hb, (patch_open r).mem_nhds hp,
      (han.continuousAt.comp (b.continuousAt hb)).eventually_ne hn] with y hy hfin h
    change G (b y) ≠ 0 at h
    dsimp only [G] at h ⊢
    rw [b.left_inv hy] at h ⊢
    rw [hb']
    exact localForm_slope J hr hfin h
  · obtain ⟨e, hsrc, hgood, hz⟩ := z_chart a hwa
    let b := chart r e
    have hb : p ∈ b.source := chart_source.mpr ⟨a, hsrc, ha.symm⟩
    have hb' : ⇑b = patch r Z := by
      funext y
      rw [show b = chart r e from rfl, chart_apply, hz]
      rfl
    have hW := (patch_analytic J hr hr hgood (show b p ∈ b.target from b.map_source hb)
      (by change r (b.symm (b p)) ≠ OnePoint.infty; rwa [b.left_inv hb])).2
    have hn : (patch r W ∘ b.symm) (b p) ≠ 0 := by
      rwa [Function.comp_apply, b.left_inv hb, he]
    refine ⟨b, ⟨r, hr, e, hgood, rfl⟩, hb, fun z => (patch r W (b.symm z))⁻¹,
      hW.inv hn, inv_ne_zero hn, ?_⟩
    filter_upwards [b.open_source.mem_nhds hb, (patch_mdiff J hr hp).2.continuousAt.eventually_ne
      (show patch r W p ≠ 0 from (he W).symm ▸ hwa)] with y hy hw
    rw [b.left_inv hy, hb']
    exact localForm_nonzero J hw

theorem form_germ (p : Cmp l) : HasGerm J p (form J) := by
  let := (atlas J).toChartedSpace
  by_cases hp : p = OnePoint.infty
  · subst p
    have hfin : J.j OnePoint.infty ≠ OnePoint.infty := by
      rw [at_infty J]
      exact OnePoint.coe_ne_infty _
    obtain ⟨e, he, hx, g, hg, hn, h⟩ := hasGerm_local J (Or.inr rfl) hfin
    refine ⟨e, he, hx, fun z => -g z, hg.neg, neg_ne_zero.mpr hn, ?_⟩
    filter_upwards [form_near_infty J, h] with y hy hy'
    rw [hy, hy']
    exact (neg_smul _ _).symm
  · obtain ⟨e, he, hx, g, hg, hn, h⟩ := hasGerm_local J (Or.inl rfl) hp
    refine ⟨e, he, hx, g, hg, hn, ?_⟩
    filter_upwards [(patch_open (1 : Map l)).mem_nhds hp, h] with y hy hy'
    change y ≠ OnePoint.infty at hy
    simpa only [form, ite_eq_right hy] using hy'

theorem form_ne_zero (p : Cmp l) : form J p ≠ 0 := by
  let := (atlas J).toChartedSpace
  obtain ⟨e, he, hx, g, _, hn, h⟩ := form_germ J p
  rw [h.self_of_nhds]
  exact smul_ne_zero hn ((atlas J).mfderiv_chart_ne_zero e he p hx)

end LowDimensionalTopology.Geometry.Surfaces.Legendre
