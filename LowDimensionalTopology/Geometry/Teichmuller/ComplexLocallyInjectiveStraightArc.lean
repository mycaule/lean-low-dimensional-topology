module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A ray for a locally injective straight complex arc

Only local injectivity is used to identify overlapping affine lines.
Connectedness and continuity give one line on the closed interval.
Nonvanishing away from the zero endpoint then gives one positive ray by
the intermediate value theorem; global injectivity is not assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter AffineSubspace
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

private theorem complex_affineLines_eq_of_locally_injective_germ
    {f : ℝ → ℂ} {t : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t) (hinj : InjOn f U) {p q r s : ℂ}
    (hpq : ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, p, q])
    (hrs : ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, r, s]) :
    line[ℝ, p, q] = line[ℝ, r, s] := by
  have hI : ∀ᶠ u in 𝓝 t, u ∈ U := hU
  have hnear : ∀ᶠ u in 𝓝[≠] t,
      f u ∈ line[ℝ, p, q] ∧ f u ∈ line[ℝ, r, s] ∧ u ∈ U ∧ u ≠ t := by
    filter_upwards [hpq.filter_mono nhdsWithin_le_nhds,
      hrs.filter_mono nhdsWithin_le_nhds,
      hI.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu₁ hu₂ hu₃ hu₄
    exact ⟨hu₁, hu₂, hu₃, hu₄⟩
  obtain ⟨u, hu₁, hu₂, hu₃, hu₄⟩ := hnear.exists
  have hne : f u ≠ f t := fun h =>
    hu₄ (hinj hu₃ hI.self_of_nhds h)
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hu₁ hpq.self_of_nhds hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hu₂ hrs.self_of_nhds hne)

private theorem complex_arc_mem_endpoint_line_of_local_injectivity
    {f : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn f (Icc 0 ε)) (hends : f 0 ≠ f ε)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) ε, ∃ U ∈ 𝓝 t, InjOn f U)
    (hlocal : ∀ t ∈ Ioo (0 : ℝ) ε, ∃ p q : ℂ,
      ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, p, q]) :
    ∀ u ∈ Icc (0 : ℝ) ε, f u ∈ line[ℝ, f 0, f ε] := by
  classical
  let T := Ioo (0 : ℝ) ε
  choose P Q hPQ using fun t : T => hlocal t t.property
  let lines : T → AffineSubspace ℝ ℂ := fun t => line[ℝ, P t, Q t]
  have hlc : IsLocallyConstant lines := by
    apply (IsLocallyConstant.iff_eventually_eq lines).mpr
    intro t
    have hN := (continuous_subtype_val.tendsto t).eventually (hPQ t).eventually_nhds
    filter_upwards [hN] with u hu
    obtain ⟨U, hU, hi⟩ := hinj u u.property
    exact complex_affineLines_eq_of_locally_injective_germ hU hi (hPQ u) hu
  let : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let t₀ : T := ⟨ε / 2, by constructor <;> linarith⟩
  have hinner : MapsTo f T (lines t₀ : Set ℂ) := by
    intro u hu
    have hmem := (hPQ ⟨u, hu⟩).self_of_nhds
    change f u ∈ lines ⟨u, hu⟩ at hmem
    rwa [hlc.apply_eq_of_preconnectedSpace ⟨u, hu⟩ t₀] at hmem
  have hclosed : IsClosed (lines t₀ : Set ℂ) :=
    (lines t₀).isClosed_of_finiteDimensional
  have hfull : MapsTo f (Icc 0 ε) (lines t₀ : Set ℂ) := by
    have h := hinner.closure_of_continuousOn (by
      simpa only [T, closure_Ioo hε.ne] using hc)
    simpa only [T, closure_Ioo hε.ne, hclosed.closure_eq] using h
  have hline : line[ℝ, f 0, f ε] = lines t₀ :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne
      (hfull (left_mem_Icc.mpr hε.le)) (hfull (right_mem_Icc.mpr hε.le)) hends
  intro u hu
  rw [hline]
  exact hfull hu

/-- A continuous complex arc, locally injective and locally straight in its
interior, starts along one positive ray if its initial point is zero and it
has no later zero. Neither global injectivity nor a velocity is assumed. -/
theorem complex_arc_ray_of_locally_injective_affineLine
    {f : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn f (Icc 0 ε)) (hzero : f 0 = 0)
    (hne : ∀ u ∈ Ioc (0 : ℝ) ε, f u ≠ 0)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) ε, ∃ U ∈ 𝓝 t, InjOn f U)
    (hlocal : ∀ t ∈ Ioo (0 : ℝ) ε, ∃ p q : ℂ,
      ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, p, q]) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ u ∈ Icc (0 : ℝ) ε,
      ∃ ρ : ℝ, 0 ≤ ρ ∧ f u = (ρ : ℂ) * v := by
  have hfε : f ε ≠ 0 := hne ε ⟨hε, le_rfl⟩
  have hends : f 0 ≠ f ε := by rw [hzero]; exact Ne.symm hfε
  have hline := complex_arc_mem_endpoint_line_of_local_injectivity hε hc hends hinj hlocal
  let r : ℝ → ℝ := fun u => (f u / f ε).re
  have hrform (u : ℝ) (hu : u ∈ Icc 0 ε) : f u = (r u : ℂ) * f ε := by
    have hm := hline u hu
    rw [hzero] at hm
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
    have ht' : (t : ℂ) * f ε = f u := by
      simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        sub_zero, add_zero, Complex.real_smul] using ht
    have hr : r u = t := by
      dsimp only [r]
      rw [← ht', mul_div_cancel_right₀ _ hfε, Complex.ofReal_re]
    rw [hr]
    exact ht'.symm
  have hrc : ContinuousOn r (Icc 0 ε) :=
    Complex.continuous_re.comp_continuousOn (hc.div_const (f ε))
  have hr0 : r 0 = 0 := by simp only [r, hzero, zero_div, Complex.zero_re]
  have hrε : r ε = 1 := by simp only [r, div_self hfε, Complex.one_re]
  have hrnonneg (u : ℝ) (hu : u ∈ Icc 0 ε) : 0 ≤ r u := by
    by_contra h
    have hneg : r u < 0 := lt_of_not_ge h
    have hu0 : 0 < u := by
      by_contra h'
      have hu' : u = 0 := le_antisymm (le_of_not_gt h') hu.1
      rw [hu', hr0] at hneg
      exact (lt_irrefl 0) hneg
    have hIV := intermediate_value_Icc hu.2
      (hrc.mono (Icc_subset_Icc hu.1 le_rfl))
      (show (0 : ℝ) ∈ Icc (r u) (r ε) from ⟨hneg.le, by rw [hrε]; exact zero_le_one⟩)
    obtain ⟨v, hv, hv0⟩ := hIV
    apply hne v ⟨hu0.trans_le hv.1, hv.2⟩
    rw [hrform v ⟨hu.1.trans hv.1, hv.2⟩, hv0, Complex.ofReal_zero, zero_mul]
  have hnorm : 0 < ‖f ε‖ := norm_pos_iff.mpr hfε
  have hnormC : (‖f ε‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm.ne'
  let v : ℂ := f ε / (‖f ε‖ : ℂ)
  refine ⟨v, ?_, ?_⟩
  · dsimp only [v]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm,
      div_self hnorm.ne']
  · intro u hu
    refine ⟨r u * ‖f ε‖, mul_nonneg (hrnonneg u hu) hnorm.le, ?_⟩
    rw [hrform u hu]
    dsimp only [v]
    push_cast
    field_simp [hnormC]

end LowDimensionalTopology.Geometry.Teichmuller
