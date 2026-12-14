module

public import LowDimensionalTopology.Geometry.Teichmuller.AnyInitialNaturalParameter
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedTeichmuller

/-!
# Teichmüller maps with a positive signed axis factor

The axis factor may lie on either side of one. Initial and terminal quadratic
differentials, their zero orders, and the actual homeomorphism are retained.
Analytic APIs are from Wu Xiaobin's Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u v w

/-- Horizontal multiplication by a positive factor, with the vertical axis fixed. -/
def axisStretch (K : ℝ) (z : ℂ) : ℂ := (K * z.re : ℝ) + z.im * I

@[simp] theorem axisStretch_re (K : ℝ) (z : ℂ) : (axisStretch K z).re = K * z.re := by
  simp [axisStretch]

@[simp] theorem axisStretch_im (K : ℝ) (z : ℂ) : (axisStretch K z).im = z.im := by
  simp [axisStretch]

@[simp] theorem axisStretch_one (z : ℂ) : axisStretch 1 z = z := by
  apply Complex.ext <;> simp

theorem axisStretch_mul (K L : ℝ) (z : ℂ) :
    axisStretch K (axisStretch L z) = axisStretch (K * L) z := by
  apply Complex.ext <;> simp [mul_assoc]

theorem axisStretch_inv {K : ℝ} (hK : K ≠ 0) (z : ℂ) :
    axisStretch K⁻¹ (axisStretch K z) = z := by
  rw [axisStretch_mul, inv_mul_cancel₀ hK, axisStretch_one]

theorem axisStretch_neg (K : ℝ) (z : ℂ) : axisStretch K (-z) = -axisStretch K z := by
  apply Complex.ext <;> simp

theorem axisStretch_rotate {K : ℝ} (hK : K ≠ 0) (z : ℂ) :
    I / (K : ℂ) * axisStretch K z = axisStretch K⁻¹ (I * z) := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  apply Complex.ext <;> simp [axisStretch, div_eq_mul_inv, Complex.inv_re, Complex.inv_im]
  · field_simp

theorem teichStretch_eq_axisStretch {k : ℝ} (hk : k < 1) (z : ℂ) :
    teichStretch k z = axisStretch ((1 + k) / (1 - k)) z := by
  apply Complex.ext
  · simpa only [axisStretch_re] using (s26u_teichStretch_real_form hk z).1
  · simpa only [axisStretch_im] using (s26u_teichStretch_real_form hk z).2

section Raw
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Multiplying a natural coordinate by `c` multiplies its differential by `c²`. -/
theorem naturalParameter_mul {q : X → ℂ → ℂ} {p : X} {ζ : ℂ → ℂ}
    (hζ : IsNaturalParameterAt q p ζ) {c : ℂ} (hc : c ≠ 0) :
    IsNaturalParameterAt (c ^ 2 • q) p (fun z => c * ζ z) := by
  refine ⟨analyticAt_const.mul hζ.1, by simp [hζ.2.1], ?_, ?_⟩
  · rw [deriv_const_mul_field']
    exact mul_ne_zero hc hζ.2.2.1
  · filter_upwards [hζ.2.2.2] with z hz
    rw [deriv_const_mul_field', mul_pow, hz]
    rfl

/-- An actual axis stretch, including factors less than one. -/
structure IsAxisTeichmullerMap (f : X ≃ₜ Y) (q : X → ℂ → ℂ)
    (r : Y → ℂ → ℂ) (K : ℝ) : Prop where
  qc : IsQCRS f
  initial : IsHolQuadDiff q
  initial_ne : q ≠ 0
  terminal : IsHolQuadDiff r
  terminal_ne : r ≠ 0
  factor_pos : 0 < K
  regular_iff : ∀ p : X, IsRegularPoint q p ↔ IsRegularPoint r (f p)
  zero_iff : ∀ (p : X) (n : ℕ), IsZeroOfOrder q p n ↔ IsZeroOfOrder r (f p) n
  regular : ∀ p : X, IsRegularPoint q p →
    ∃ ζ η : ℂ → ℂ, IsNaturalParameterAt q p ζ ∧ IsNaturalParameterAt r (f p) η ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), η (localMapExpr f p z) = axisStretch K (ζ z)

theorem IsAxisTeichmullerMap.of_teichmuller [T2Space X] [ConnectedSpace X]
    [T2Space Y] [ConnectedSpace Y]
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k : ℝ}
    (hf : IsTeichmullerMap f q r k) :
    IsAxisTeichmullerMap f q r ((1 + k) / (1 - k)) := by
  have hrne : r ≠ 0 := utm_terminal_ne hf
  refine ⟨hf.qc, hf.initial, hf.initial_ne, hf.terminal, hrne,
    div_pos (by linarith [hf.k_nonneg]) (by linarith [hf.k_lt_one]), ?_, ?_, ?_⟩
  · intro p
    refine ⟨fun hp => (hf.regular p hp).1, fun hp => ?_⟩
    obtain ⟨m, ζ, Z, hD⟩ := s26d_a_data_exists hf.initial hf.initial_ne p
    obtain ⟨n, η, W, hE⟩ := s26d_a_data_exists hf.terminal hrne (f p)
    have heq : m = n := utm_x1_order_unique (hf.zero p m hD.order) hE.order
    exact hD.regular_iff.mpr (heq.trans (hE.regular_iff.mp hp))
  · intro p n
    refine ⟨hf.zero p n, fun hn => ?_⟩
    simpa only [f.symm_apply_apply] using utm_x1_zero_symm hf (f p) n hn
  · intro p hp
    obtain ⟨_, ζ, η, hζ, hη, hev⟩ := hf.regular p hp
    exact ⟨ζ, η, hζ, hη, hev.mono fun z hz => hz.trans (teichStretch_eq_axisStretch hf.k_lt_one _)⟩

/-- Every supplied centered initial natural parameter is compatible with an axis map. -/
theorem IsAxisTeichmullerMap.anyInitialNaturalParameter
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    (hf : IsAxisTeichmullerMap f q r K) (p : X) (hp : IsRegularPoint q p)
    {ζ : ℂ → ℂ} (hζ : IsNaturalParameterAt q p ζ) :
    ∃ η : ℂ → ℂ, IsNaturalParameterAt r (f p) η ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), η (localMapExpr f p z) = axisStretch K (ζ z) := by
  obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular p hp
  rcases eq25_3_natural_parameter_unique hA.1 hζ.1 hA.2.1 hζ.2.1
    hA.2.2.2 hζ.2.2.2 hp with hsign | hsign
  · exact ⟨B, hB, by filter_upwards [hrel, hsign] with z hz hs; simpa only [hs] using hz⟩
  · have hBn : IsNaturalParameterAt r (f p) (-B) := by
      refine ⟨hB.1.neg, by simp only [Pi.neg_apply, hB.2.1, neg_zero], ?_, ?_⟩
      · rw [deriv.neg]
        exact neg_ne_zero.mpr hB.2.2.1
      · filter_upwards [hB.2.2.2] with w hw
        rw [deriv.neg, neg_sq, hw]
    refine ⟨-B, hBn, ?_⟩
    filter_upwards [hrel, hsign] with z hz hs
    change -B (localMapExpr f p z) = axisStretch K (ζ z)
    rw [hs, axisStretch_neg] at hz
    simpa only [neg_neg] using congrArg (fun w : ℂ => -w) hz

end Raw
end LowDimensionalTopology.Geometry.Teichmuller
