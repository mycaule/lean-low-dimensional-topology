module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Ring

/-! Two distinct cyclic sorts of a prime tuple force that tuple to be constant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

variable {p : ℕ} [Fact p.Prime]

/-- Distinct phase translates of one ordering cannot both sort a
nonconstant real tuple of prime cyclic length. -/
theorem prime_cyclic_sorted_tuple_constant
    (a : ZMod p → ℝ) (π : Equiv.Perm (Fin p)) (c d : ZMod p) (hcd : c ≠ d)
    (hc : Monotone (fun i : Fin p => a ((ZMod.finEquiv p) (π i) - c)))
    (hd : Monotone (fun i : Fin p => a ((ZMod.finEquiv p) (π i) - d))) :
    ∀ r : ZMod p, a r = a 0 := by
  classical
  let E : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let σ (t : ZMod p) : Equiv.Perm (Fin p) :=
    π.trans (E.trans ((Equiv.addRight (-t)).trans E.symm))
  have hσ (t : ZMod p) (i : Fin p) : E (σ t i) = E (π i) - t := by
    change E (E.symm (E (π i) + -t)) = _
    rw [E.apply_symm_apply, sub_eq_add_neg]
  have hσc : Monotone ((fun i : Fin p => a (E i)) ∘ σ c) := by
    intro i j hij
    change a (E (σ c i)) ≤ a (E (σ c j))
    rw [hσ, hσ]
    exact hc hij
  have hσd : Monotone ((fun i : Fin p => a (E i)) ∘ σ d) := by
    intro i j hij
    change a (E (σ d i)) ≤ a (E (σ d j))
    rw [hσ, hσ]
    exact hd hij
  have he := Tuple.unique_monotone hσc hσd
  have hper : Function.Periodic a (c - d) := by
    intro r
    obtain ⟨i, hi⟩ := (E.surjective.comp π.surjective) (r + c)
    change E (π i) = r + c at hi
    have hh := congrFun he i
    change a (E (σ c i)) = a (E (σ d i)) at hh
    rw [hσ, hσ, hi] at hh
    convert hh.symm using 1 <;> congr 1 <;> ring
  have hdelta : c - d ≠ 0 := sub_ne_zero.mpr hcd
  intro r
  have hh := hper.nsmul (r / (c - d)).val 0
  simpa only [zero_add, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hdelta] using hh

end LowDimensionalTopology.Geometry.Auxiliary.Topology
