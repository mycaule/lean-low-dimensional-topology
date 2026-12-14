module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.PencilData

/-! # Separation of the two pencil centres -/

@[expose] public section
noncomputable section

open Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Envelope Collapse

theorem cross_ne_zero {a b : Column} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ¬ Proportional a b) : a ⨯₃ b ≠ 0 := by
  intro h
  apply hab
  apply proportional_of_minors ha hb
  have h₀ := congrFun h (0 : Fin 3)
  have h₁ := congrFun h (1 : Fin 3)
  have h₂ := congrFun h (2 : Fin 3)
  change a 1 * b 2 - a 2 * b 1 = 0 at h₀
  change a 2 * b 0 - a 0 * b 2 = 0 at h₁
  change a 0 * b 1 - a 1 * b 0 = 0 at h₂
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem common_kernel {N M : Column →ₗ[ℝ] Column} {a b : Column}
    (hab : ¬ Proportional a b)
    (hN : ∀ x, N x = 0 ↔ ∃ t : ℝ, x = t • a)
    (hM : ∀ x, M x = 0 ↔ ∃ t : ℝ, x = t • b)
    {x : Column} (hn : N x = 0) (hm : M x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨s, hs⟩ := (hN x).mp hn
  obtain ⟨t, ht⟩ := (hM x).mp hm
  have hs' : s ≠ 0 := fun h => hx (by rw [hs, h, zero_smul])
  have ht' : t ≠ 0 := fun h => hx (by rw [ht, h, zero_smul])
  exact hab (Proportional.trans (Proportional.symm ⟨s, hs', hs⟩) ⟨t, ht', ht⟩)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
