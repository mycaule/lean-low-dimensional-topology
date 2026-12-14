module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Counting genuinely separated real parameters in a bounded interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A finite set of actual parameters separated by `ε` has cardinality
at most the interval length divided by `ε`, with one endpoint allowance. -/
theorem separated_real_finset_card_mul_le
    (E : Finset ℝ) (a b ε : ℝ) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hE : ∀ x ∈ E, x ∈ Icc a b)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x < y → ε ≤ y - x) :
    ε * E.card ≤ b - a + ε := by
  classical
  induction E using Finset.strongInductionOn generalizing a b with
  | _ E ih =>
    by_cases hne : E.Nonempty
    · let m := E.min' hne
      have hm : m ∈ E := E.min'_mem hne
      have hcard : (E.erase m).card + 1 = E.card := Finset.card_erase_add_one hm
      have hcardR : ((E.erase m).card : ℝ) + 1 = E.card := by exact_mod_cast hcard
      by_cases hrest : (E.erase m).Nonempty
      · have hrestE (x : ℝ) (hx : x ∈ E.erase m) : x ∈ Icc (m + ε) b := by
          obtain ⟨hxm, hxE⟩ := Finset.mem_erase.mp hx
          have hmx : m < x := lt_of_le_of_ne (E.min'_le x hxE) hxm.symm
          exact ⟨by linarith [hsep m hm x hxE hmx], (hE x hxE).2⟩
        have hmb : m + ε ≤ b := by
          obtain ⟨x, hx⟩ := hrest
          exact (hrestE x hx).1.trans (hrestE x hx).2
        have hcount := ih (E.erase m) (Finset.erase_ssubset hm) (m + ε) b hmb
          hrestE (fun x hx y hy hxy =>
            hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        rw [← hcardR]
        have ham := (hE m hm).1
        nlinarith
      · have hzero : E.erase m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrest
        have hcardone : (E.card : ℝ) = 1 := by
          rw [← hcardR, hzero, Finset.card_empty, Nat.cast_zero, zero_add]
        rw [hcardone, mul_one]
        linarith
    · have hzero : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hzero, Finset.card_empty, Nat.cast_zero, mul_zero]
      linarith

end LowDimensionalTopology.Geometry.Surfaces
