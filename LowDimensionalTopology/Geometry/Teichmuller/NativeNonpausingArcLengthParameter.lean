module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A non-pausing arclength representative of the actual native path

Mathlib's natural parametrization supplies the exact continuous monotone
clock. Positive unit speed excludes constant parameter intervals in the
representative, including when the original path has pauses. No interval
fiber or injectivity condition is imposed on the original path.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A native Lipschitz path between distinct endpoints has a non-pausing
Lipschitz representative and factors through its continuous monotone clock. -/
theorem native_path_nonpausing_arclength_parameter
    {a b : UpperHalfPlane} (α : Path a b) (hab : a ≠ b)
    (hLip : ∃ K : NNReal,
      LipschitzOnWith K (fun u : ℝ => (α.extend u : ℂ)) (Icc 0 1)) :
    ∃ (κ : Path a b) (K : NNReal) (σ : unitInterval → unitInterval)
      (hσ : Continuous σ) (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1),
      NativePathHasNoPause κ ∧
      LipschitzOnWith K (fun u : ℝ => (κ.extend u : ℂ)) (Icc 0 1) ∧
      Monotone σ ∧ α = κ.reparam σ hσ hσ0 hσ1 := by
  classical
  obtain ⟨Kα, hKα⟩ := hLip
  let f : ℝ → ℂ := fun u => (α.extend u : ℂ)
  let J : Set ℝ := Icc 0 1
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  have hBV : LocallyBoundedVariationOn f J := hKα.locallyBoundedVariationOn
  have hBVall : BoundedVariationOn f J := by
    simpa only [J, inter_self] using hBV 0 1 h0 h1
  let T : ℝ → ℝ := variationOnFromTo f J 0
  have hT0 : T 0 = 0 := variationOnFromTo.self f J 0
  have hTmono : MonotoneOn T J := variationOnFromTo.monotoneOn hBV h0
  have hTc : ContinuousOn T J := fun u hu =>
    (hBVall.continuousWithinAt_variationOnFromTo_iff h0 hu).mpr
      (hKα.continuousOn u hu)
  let l : ℝ := T 1
  have hl0 : 0 ≤ l := variationOnFromTo.nonneg_of_le f J zero_le_one
  have hl : 0 < l := by
    by_contra h
    have hzero : l = 0 := le_antisymm (le_of_not_gt h) hl0
    have he := variationOnFromTo.edist_zero_of_eq_zero hBV h0 h1 hzero
    have hfends : f 0 = f 1 := edist_eq_zero.mp he
    apply hab
    apply UpperHalfPlane.coe_injective
    simpa only [f, Path.extend_zero, Path.extend_one] using hfends
  have hTrange : T '' J = Icc 0 l := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hT0 ▸ hTmono h0 hu hu.1, hTmono hu h1 hu.2⟩
    · have hIVT := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one) hTc
      simpa only [hT0] using hIVT
  let c : ℝ → ℂ := naturalParameterization f J 0
  have hfactor (u : ℝ) (hu : u ∈ J) : c (T u) = f u :=
    edist_eq_zero.mp (edist_naturalParameterization_eq_zero hBV h0 hu)
  have hspeed : HasUnitSpeedOn c (Icc 0 l) := by
    have h := has_unit_speed_naturalParameterization f hBV h0
    change HasUnitSpeedOn c (T '' J) at h
    rwa [hTrange] at h
  have hcForward : ∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l, x ≤ y →
      edist (c x) (c y) ≤ edist x y := by
    intro x hx y hy hxy
    have h := eVariationOn.edist_le c (s := Icc 0 l ∩ Icc x y)
      ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
    rw [hspeed hx hy] at h
    rw [edist_dist x y, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    simpa only [NNReal.coe_one, one_mul] using h
  have hcLip : LipschitzOnWith 1 c (Icc 0 l) := by
    intro x hx y hy
    change edist (c x) (c y) ≤ (1 : ENNReal) * edist x y
    rw [one_mul]
    rcases le_total x y with hxy | hyx
    · exact hcForward x hx y hy hxy
    · rw [edist_comm (c x), edist_comm x]
      exact hcForward y hy x hx hyx
  have hscale (u : ℝ) (hu : u ∈ J) : l * u ∈ Icc 0 l :=
    ⟨mul_nonneg hl.le hu.1, by nlinarith [hu.2]⟩
  let K : NNReal := ⟨l, hl.le⟩
  have hcScaled : LipschitzOnWith K (fun u : ℝ => c (l * u)) J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    calc
      dist (c (l * u)) (c (l * v)) ≤ dist (l * u) (l * v) := by
        simpa only [NNReal.coe_one, one_mul] using
          hcLip.dist_le_mul (l * u) (hscale u hu) (l * v) (hscale v hv)
      _ = (K : ℝ) * dist u v := by
        change |l * u - l * v| = l * |u - v|
        rw [← mul_sub, abs_mul, abs_of_nonneg hl.le]
  have hpre (u : unitInterval) : ∃ t ∈ J, T t = l * (u : ℝ) := by
    have hmem := hscale (u : ℝ) u.property
    rw [← hTrange] at hmem
    exact hmem
  have hcIm (u : unitInterval) : 0 < (c (l * (u : ℝ))).im := by
    obtain ⟨t, ht, he⟩ := hpre u
    rw [← he, hfactor t ht]
    exact (α.extend t).im_pos
  have hcContinuous : Continuous (fun u : unitInterval => c (l * (u : ℝ))) :=
    hcScaled.continuousOn.comp_continuous continuous_subtype_val (fun u => u.property)
  have hc0 : c 0 = (a : ℂ) := by
    simpa only [hT0, f, Path.extend_zero] using hfactor 0 h0
  have hc1 : c l = (b : ℂ) := by
    simpa only [f, Path.extend_one] using hfactor 1 h1
  let κ : Path a b :=
    ⟨⟨fun u => ⟨c (l * (u : ℝ)), hcIm u⟩, hcContinuous.upperHalfPlaneMk hcIm⟩,
      by apply UpperHalfPlane.coe_injective; simpa only [Set.Icc.coe_zero, mul_zero] using hc0,
      by apply UpperHalfPlane.coe_injective; simpa only [Set.Icc.coe_one, mul_one] using hc1⟩
  have hκLip : LipschitzOnWith K (fun u : ℝ => (κ.extend u : ℂ)) J := by
    intro u hu v hv
    change edist (κ.extend u : ℂ) (κ.extend v : ℂ) ≤ (K : ENNReal) * edist u v
    rw [κ.extend_apply hu, κ.extend_apply hv]
    change edist (c (l * u)) (c (l * v)) ≤ (K : ENNReal) * edist u v
    exact hcScaled hu hv
  have hcNoPause (s t : ℝ) (hs : s ∈ Icc 0 l) (ht : t ∈ Icc 0 l)
      (hst : s < t) : ∃ x ∈ Icc s t, c x ≠ c s := by
    by_contra! hconst
    have hzero : eVariationOn c (Icc 0 l ∩ Icc s t) = 0 := by
      apply (eVariationOn.eq_zero_iff c).mpr
      intro x hx y hy
      rw [hconst x hx.2, hconst y hy.2, edist_self]
    have he := hspeed hs ht
    rw [hzero, NNReal.coe_one, one_mul] at he
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst))) he.symm
  have hκNoPause : NativePathHasNoPause κ := by
    intro s t hst
    obtain ⟨x, hx, hne⟩ := hcNoPause (l * (s : ℝ)) (l * (t : ℝ))
      (hscale (s : ℝ) s.property) (hscale (t : ℝ) t.property)
      (mul_lt_mul_of_pos_left (show (s : ℝ) < (t : ℝ) from hst) hl)
    have hxI : x / l ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (((hscale (s : ℝ) s.property).1).trans hx.1) hl.le,
        (div_le_one hl).mpr (hx.2.trans (hscale (t : ℝ) t.property).2)⟩
    let w : unitInterval := ⟨x / l, hxI⟩
    have hsw : (s : ℝ) ≤ x / l :=
      (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using hx.1)
    have hwt : x / l ≤ (t : ℝ) :=
      (div_le_iff₀ hl).mpr (by simpa only [mul_comm] using hx.2)
    refine ⟨w, ⟨hsw, hwt⟩, ?_⟩
    intro he
    apply hne
    have hec := congrArg UpperHalfPlane.coe he
    change c (l * (x / l)) = c (l * (s : ℝ)) at hec
    rwa [mul_div_cancel₀ _ hl.ne'] at hec
  let σ : unitInterval → unitInterval := fun u =>
    ⟨T (u : ℝ) / l,
      div_nonneg (hT0 ▸ hTmono h0 u.property u.property.1) hl.le,
      (div_le_one hl).mpr (hTmono u.property h1 u.property.2)⟩
  have hσ : Continuous σ := by
    apply Continuous.subtype_mk
    exact (hTc.comp_continuous continuous_subtype_val (fun u => u.property)).div_const l
  have hσ0 : σ 0 = 0 := by
    apply Subtype.ext
    change T 0 / l = 0
    rw [hT0, zero_div]
  have hσ1 : σ 1 = 1 := by
    apply Subtype.ext
    change l / l = 1
    exact div_self hl.ne'
  have hσmono : Monotone σ := by
    intro u v huv
    exact div_le_div_of_nonneg_right (hTmono u.property v.property huv) hl.le
  refine ⟨κ, K, σ, hσ, hσ0, hσ1, hκNoPause, hκLip, hσmono, ?_⟩
  apply Path.ext
  funext u
  apply UpperHalfPlane.coe_injective
  change (α u : ℂ) = c (l * (T (u : ℝ) / l))
  have hcanc : l * (T (u : ℝ) / l) = T (u : ℝ) := by field_simp [hl.ne']
  rw [hcanc, hfactor (u : ℝ) u.property]
  exact congrArg (fun z : UpperHalfPlane => (z : ℂ)) (α.extend_apply u.property).symm

end LowDimensionalTopology.Geometry.Teichmuller
