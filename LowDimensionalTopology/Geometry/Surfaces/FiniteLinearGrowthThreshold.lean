module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-! A finite family with a common positive linear slope exceeds any prescribed
threshold simultaneously, in each of two independently controlled directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The two growth estimates are separate hypotheses, so the resulting
common threshold controls both directions at once. -/
theorem exists_uniform_nat_threshold_of_linear_growth
    {ι : Type*} (F : Finset ι) (x : ℝ) (hx : 0 < x)
    (b : ι → ℝ) (p m : ℕ → ι → ℝ)
    (h : ∀ n : ℕ, 0 < n → ∀ i ∈ F,
      ((n : ℝ) * x ≤ b i + p n i) ∧ ((n : ℝ) * x ≤ b i + m n i)) (M : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ i ∈ F, M < p n i ∧ M < m n i := by
  let B : ℝ := ∑ i ∈ F, |b i|
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((M + B) / x) 0)
  have hNR : 0 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNN : 0 < N := Nat.cast_pos.mp hNR
  have hNB : M + B < (N : ℝ) * x :=
    (div_lt_iff₀ hx).mp (lt_of_le_of_lt (le_max_left _ _) hN)
  refine ⟨N, hNN, ?_⟩
  intro n hn i hi
  have hbi : b i ≤ B := (le_abs_self (b i)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (b j)) hi)
  have hnx : (N : ℝ) * x ≤ (n : ℝ) * x :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hx.le
  have hni : 0 < n := lt_of_lt_of_le hNN hn
  have hb := h n hni i hi
  constructor <;> linarith [hb.1, hb.2]

end LowDimensionalTopology.Geometry.Surfaces
