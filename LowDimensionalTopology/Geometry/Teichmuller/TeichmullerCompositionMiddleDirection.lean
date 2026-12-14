module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerCompositionDirections

/-! The two quadratic differentials at the join of a maximal extremal composition align. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X Y Z : Type u}
  [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [T2Space Z] [ConnectedSpace Z] [IsManifold 𝓘(ℂ) ω Z]

/-- In a maximal composition, the first terminal differential is a positive
multiple of the second initial differential on the unchanged middle surface. -/
theorem teichmullerComposition_middle_proportional
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z}
    {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    {s : Y → ℂ → ℂ} {v : Z → ℂ → ℂ}
    {w : X → ℂ → ℂ} {zeta : Z → ℂ → ℂ} {a b c : ℝ}
    (hf : IsTeichmullerMap f q r a) (hg : IsTeichmullerMap g s v b)
    (hh : IsTeichmullerMap (f.trans g) w zeta c)
    (ha : 0 < a) (hb : 0 < b) (hc : c = (a + b) / (1 + a * b)) :
    ∃ d : ℝ, 0 < d ∧ r = (d : ℂ) • s := by
  obtain ⟨e, he, hdir⟩ := teichmullerComposition_initial_proportional hf hg hh ha hb hc
  have hscaled := s29_e12_teichMap_smul hh (inv_pos.mpr he)
  have hinit : ((e⁻¹ : ℝ) : ℂ) • w = q := by
    rw [hdir, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ he.ne', Complex.ofReal_one, one_smul]
  rw [hinit] at hscaled
  have hrel := (IsAxisTeichmullerMap.of_teichmuller hf).symm.trans
    (IsAxisTeichmullerMap.of_teichmuller hscaled)
  have hmap : f.symm.trans (f.trans g) = g := by
    ext y
    exact congrArg g (f.apply_symm_apply y)
  have hKapos : 0 < (1 + a) / (1 - a) :=
    div_pos (by linarith) (sub_pos.mpr hf.k_lt_one)
  have hKprod : (1 + c) / (1 - c) = ((1 + a) / (1 - a)) * ((1 + b) / (1 - b)) := by
    have hcden : 0 < 1 + a * b := by positivity
    have hcross := (eq_div_iff hcden.ne').mp hc
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (sub_pos.mpr hh.k_lt_one).ne'
      (mul_ne_zero (sub_pos.mpr hf.k_lt_one).ne' (sub_pos.mpr hg.k_lt_one).ne')).mpr
    linear_combination 2 * hcross
  have hKrel : ((1 + c) / (1 - c)) * ((1 + a) / (1 - a))⁻¹ = (1 + b) / (1 - b) := by
    rw [hKprod]
    calc
      _ = ((1 + b) / (1 - b)) * (((1 + a) / (1 - a)) * ((1 + a) / (1 - a))⁻¹) := by ring
      _ = (1 + b) / (1 - b) := by rw [mul_inv_cancel₀ hKapos.ne', mul_one]
  rw [hmap, hKrel] at hrel
  have hKb : 1 ≤ (1 + b) / (1 - b) := s26u_one_le_K hg.k_nonneg hg.k_lt_one
  have hrelT := hrel.to_teichmuller hKb
  have hparameter : (((1 + b) / (1 - b) - 1) / ((1 + b) / (1 - b) + 1)) = b := by
    apply (div_eq_iff (ne_of_gt (by linarith : 0 < (1 + b) / (1 - b) + 1))).mpr
    field_simp [(sub_pos.mpr hg.k_lt_one).ne']
    ring
  rw [hparameter] at hrelT
  obtain ⟨d, hd, hmiddle⟩ := utm_x_eq_smul_of_trans (c := Homeomorph.refl Z) hb hrelT hg
    (isBiholomorphic_id : IsBiholomorphic (Homeomorph.refl Z)) rfl
  refine ⟨d⁻¹, inv_pos.mpr hd, ?_⟩
  rw [hmiddle, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_smul]

end LowDimensionalTopology.Geometry.Teichmuller
