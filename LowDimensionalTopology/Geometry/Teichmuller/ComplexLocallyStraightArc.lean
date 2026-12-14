module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A ray at the endpoint of a locally straight complex arc

The original continuous injective arc is retained. Overlapping local affine
lines agree because their overlap contains two distinct points of the arc.
Connectedness and continuity then give one line on the closed interval.
The real coordinate on that line is monotone, even when the original
parameter has zero velocity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter AffineSubspace
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

private theorem complex_affineLines_eq_of_same_arc_germ
    {f : ℝ → ℂ} {a b t : ℝ} (hinj : InjOn f (Icc a b))
    (ht : t ∈ Ioo a b) {p q r s : ℂ}
    (hpq : ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, p, q])
    (hrs : ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, r, s]) :
    line[ℝ, p, q] = line[ℝ, r, s] := by
  have hI : ∀ᶠ u in 𝓝 t, u ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
  have hnear : ∀ᶠ u in 𝓝[≠] t,
      f u ∈ line[ℝ, p, q] ∧ f u ∈ line[ℝ, r, s] ∧ u ∈ Ioo a b ∧ u ≠ t := by
    filter_upwards [hpq.filter_mono nhdsWithin_le_nhds,
      hrs.filter_mono nhdsWithin_le_nhds,
      hI.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu₁ hu₂ hu₃ hu₄
    exact ⟨hu₁, hu₂, hu₃, hu₄⟩
  obtain ⟨u, hu₁, hu₂, hu₃, hu₄⟩ := hnear.exists
  have hne : f u ≠ f t := fun h =>
    hu₄ (hinj (Ioo_subset_Icc_self hu₃) (Ioo_subset_Icc_self ht) h)
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hu₁ hpq.self_of_nhds hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hu₂ hrs.self_of_nhds hne)

private theorem complex_arc_mem_endpoint_line_of_locally_affineLine
    {f : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn f (Icc 0 ε)) (hinj : InjOn f (Icc 0 ε))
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
    exact complex_affineLines_eq_of_same_arc_germ hinj u.property (hPQ u) hu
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
  have hends : f 0 ≠ f ε := fun h =>
    hε.ne (hinj (left_mem_Icc.mpr hε.le) (right_mem_Icc.mpr hε.le) h)
  have hline : line[ℝ, f 0, f ε] = lines t₀ :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne
      (hfull (left_mem_Icc.mpr hε.le)) (hfull (right_mem_Icc.mpr hε.le)) hends
  intro u hu
  rw [hline]
  exact hfull hu

/-- A continuous embedded complex arc, starting at zero and locally lying in
affine lines at every interior point, has one positive-ray image. No condition
is imposed on the velocity of its original parameter. -/
theorem complex_arc_ray_of_locally_affineLine
    {f : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn f (Icc 0 ε)) (hinj : InjOn f (Icc 0 ε)) (hzero : f 0 = 0)
    (hlocal : ∀ t ∈ Ioo (0 : ℝ) ε, ∃ p q : ℂ,
      ∀ᶠ u in 𝓝 t, f u ∈ line[ℝ, p, q]) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ u ∈ Icc (0 : ℝ) ε,
      ∃ ρ : ℝ, 0 ≤ ρ ∧ f u = (ρ : ℂ) * v := by
  have hline := complex_arc_mem_endpoint_line_of_locally_affineLine hε hc hinj hlocal
  have hne : f ε ≠ 0 := by
    intro h
    exact hε.ne' (hinj (right_mem_Icc.mpr hε.le) (left_mem_Icc.mpr hε.le)
      (h.trans hzero.symm))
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
      rw [← ht', mul_div_cancel_right₀ _ hne, Complex.ofReal_re]
    rw [hr]
    exact ht'.symm
  have hrc : ContinuousOn r (Icc 0 ε) :=
    Complex.continuous_re.comp_continuousOn (hc.div_const (f ε))
  have hr0 : r 0 = 0 := by simp only [r, hzero, zero_div, Complex.zero_re]
  have hrε : r ε = 1 := by simp only [r, div_self hne, Complex.one_re]
  have hri : InjOn r (Icc 0 ε) := by
    intro u hu v hv huv
    apply hinj hu hv
    rw [hrform u hu, hrform v hv, huv]
  have hrmono : MonotoneOn r (Icc 0 ε) :=
    (ContinuousOn.strictMonoOn_of_injOn_Icc hε.le (by rw [hr0, hrε]; exact zero_le_one)
      hrc hri).monotoneOn
  have hrnonneg (u : ℝ) (hu : u ∈ Icc 0 ε) : 0 ≤ r u := by
    rw [← hr0]
    exact hrmono (left_mem_Icc.mpr hε.le) hu hu.1
  have hnorm : 0 < ‖f ε‖ := norm_pos_iff.mpr hne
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
