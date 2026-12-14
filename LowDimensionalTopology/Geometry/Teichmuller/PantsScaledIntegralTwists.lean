module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsPureTwistCost

/-! The actual integral length-scaled twist lattice approaches every pure
real twist after one common positive rescaling of all coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

theorem exists_scaled_integral_twists_tendsto
    {J : Type} [Fintype J]
    (x : (J → Ioi (0 : ℝ)) × (J → ℝ)) (v : J → ℝ) :
    ∃ k : Ioi (0 : ℝ) → J → ℤ,
      Tendsto (fun r : Ioi (0 : ℝ) => r.val⁻¹ • pantsVector (shiftPants (k r) x))
        atTop (𝓝 ((0, v) : (J → ℝ) × (J → ℝ))) := by
  classical
  let l : J → ℝ := fun j => x.1 j
  choose k hk using fun r : Ioi (0 : ℝ) =>
    exists_twist_lattice_approximation l (fun j => (x.1 j).property) (r.val • v - x.2)
  have hrTop : Tendsto (fun r : Ioi (0 : ℝ) => r.val) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop (⟨max u 1, lt_max_of_lt_right zero_lt_one⟩ : Ioi (0 : ℝ))]
      with r hr
    exact (le_max_left u 1).trans hr
  refine ⟨k, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun r : Ioi (0 : ℝ) => ‖l‖ / r.val) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hrTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hlim (Eventually.of_forall fun _ => norm_nonneg _) ?_
  apply Eventually.of_forall
  intro r
  have hbound : ‖pantsVector (shiftPants (k r) x) - r.val • ((0, v) : (J → ℝ) × (J → ℝ))‖ ≤ ‖l‖ := by
    have he : pantsVector (shiftPants (k r) x) - r.val • ((0, v) : (J → ℝ) × (J → ℝ)) =
        (l, (fun j => (k r j : ℝ) * l j) - (r.val • v - x.2)) := by
      apply Prod.ext
      · funext j
        change (x.1 j : ℝ) - r.val * 0 = (x.1 j : ℝ)
        ring
      · funext j
        change x.2 j + (k r j : ℝ) * l j - r.val * v j =
          (k r j : ℝ) * l j - (r.val * v j - x.2 j)
        ring
    rw [he, Prod.norm_def, max_le_iff]
    exact ⟨le_rfl, hk r⟩
  have he : r.val⁻¹ • pantsVector (shiftPants (k r) x) - ((0, v) : (J → ℝ) × (J → ℝ)) =
      r.val⁻¹ • (pantsVector (shiftPants (k r) x) - r.val • ((0, v) : (J → ℝ) × (J → ℝ))) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ r.property.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr r.property), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hbound (inv_pos.mpr r.property).le

end LowDimensionalTopology.Geometry.Teichmuller
