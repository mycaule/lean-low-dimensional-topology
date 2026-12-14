/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularQuadraticArc

/-! Actual original-path ray tails transfer through the same increasing
clock into a regular side. No differentiability of that clock is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Transfer a right-hand original ray to the beginning of the actual side. -/
theorem initial_actual_clock_normalized_ray
    {a b : UpperHalfPlane} (γ : Path a b) (c : ℝ → ℂ)
    (σ : unitInterval → unitInterval) (hσ : Continuous σ) (hm : Monotone σ)
    (hpoint : ∀ u : unitInterval, c (u : ℝ) = (γ (σ u) : ℂ))
    (ξ : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) {v : ℂ}
    (hray : ∀ u ∈ Icc (0 : ℝ) ε, ∃ ρ : ℝ, 0 ≤ ρ ∧
      ξ (γ.extend ((σ 0 : ℝ) + u) : ℂ) = (ρ : ℂ) * v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (c t) = (ρ : ℂ) * v := by
  let C : ℝ → ℝ := fun t => (σ (projIcc 0 1 zero_le_one t) : ℝ)
  have hC : Continuous C := continuous_subtype_val.comp (hσ.comp continuous_projIcc)
  have hC0 : C 0 = (σ 0 : ℝ) := by
    dsimp only [C]
    rw [projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, C t < (σ 0 : ℝ) + ε := by
    have h := hC.continuousAt.eventually
      (gt_mem_nhds (show C 0 < (σ 0 : ℝ) + ε by rw [hC0]; linarith))
    exact h.filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hnear, hI] with t ht hti
  let u : unitInterval := ⟨t, Ioo_subset_Icc_self hti⟩
  have hCt : C t = (σ u : ℝ) := by dsimp only [C]; rw [projIcc_of_mem zero_le_one u.property]
  have hdiff : (σ u : ℝ) - σ 0 ∈ Icc (0 : ℝ) ε :=
    ⟨sub_nonneg.mpr (hm (show (0 : unitInterval) ≤ u from bot_le)), by rw [hCt] at ht; linarith⟩
  obtain ⟨ρ, hρ, he⟩ := hray _ hdiff
  have hsum : (σ 0 : ℝ) + ((σ u : ℝ) - σ 0) = (σ u : ℝ) := by ring
  rw [hsum, γ.extend_apply (σ u).property] at he
  exact ⟨ρ, hρ, (congrArg ξ (hpoint u)).trans he⟩

/-- Transfer a left-hand original ray to the reversed terminal side. -/
theorem terminal_actual_clock_normalized_ray
    {a b : UpperHalfPlane} (γ : Path a b) (c : ℝ → ℂ)
    (σ : unitInterval → unitInterval) (hσ : Continuous σ) (hm : Monotone σ)
    (hpoint : ∀ u : unitInterval, c (u : ℝ) = (γ (σ u) : ℂ))
    (ξ : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) {v : ℂ}
    (hray : ∀ u ∈ Icc (0 : ℝ) ε, ∃ ρ : ℝ, 0 ≤ ρ ∧
      ξ (γ.extend ((σ 1 : ℝ) - u) : ℂ) = (ρ : ℂ) * v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (c (1 - t)) = (ρ : ℂ) * v := by
  let C : ℝ → ℝ := fun t => (σ (projIcc 0 1 zero_le_one (1 - t)) : ℝ)
  have hC : Continuous C := continuous_subtype_val.comp
    (hσ.comp (continuous_projIcc.comp (by fun_prop : Continuous (fun t : ℝ => 1 - t))))
  have hC0 : C 0 = (σ 1 : ℝ) := by
    dsimp only [C]
    rw [sub_zero, projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, (σ 1 : ℝ) - ε < C t := by
    have h := hC.continuousAt.eventually
      (lt_mem_nhds (show (σ 1 : ℝ) - ε < C 0 by rw [hC0]; linarith))
    exact h.filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hnear, hI] with t ht hti
  have hmem : 1 - t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith only [hti.1, hti.2]
  let u : unitInterval := ⟨1 - t, hmem⟩
  have hCt : C t = (σ u : ℝ) := by dsimp only [C]; rw [projIcc_of_mem zero_le_one u.property]
  have hdiff : (σ 1 : ℝ) - σ u ∈ Icc (0 : ℝ) ε :=
    ⟨sub_nonneg.mpr (hm (show u ≤ (1 : unitInterval) from le_top)), by rw [hCt] at ht; linarith⟩
  obtain ⟨ρ, hρ, he⟩ := hray _ hdiff
  have hsum : (σ 1 : ℝ) - ((σ 1 : ℝ) - σ u) = (σ u : ℝ) := by ring
  rw [hsum, γ.extend_apply (σ u).property] at he
  exact ⟨ρ, hρ, (congrArg ξ (hpoint u)).trans he⟩

end LowDimensionalTopology.Geometry.Teichmuller
