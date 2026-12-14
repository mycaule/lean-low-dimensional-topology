module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.ZMod.Basic

/-!
# The alternating-operator Dold obstruction

The descent argument adapts the chain-level proof in google-deepmind/formal-papers,
`PaperLib/AlgebraicTopology/Equivariant/AugComplex/Basic.lean`. The two operators are kept
separate, so the result applies to the cyclic difference and norm at every prime.
The original obstruction is due to A. Dold, *Simple proofs of some Borsuk--Ulam results*,
Contemporary Mathematics 19 (1983).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Auxiliary
universe u v
variable {k : Type u} [CommRing k]

/-- An augmented complex with two alternating augmentation-zero chain operators. -/
structure AlternatingAugmentedComplex (C : ℕ → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] where
  d : ∀ i, C (i + 1) →ₗ[k] C i
  aug : C 0 →ₗ[k] k
  op : ZMod 2 → ∀ i, C i →ₗ[k] C i
  d_comp_d : ∀ i, (d i).comp (d (i + 1)) = 0
  aug_comp_d : aug.comp (d 0) = 0
  d_comp_op : ∀ e i, (d i).comp (op e (i + 1)) = (op e i).comp (d i)
  aug_comp_op : ∀ e, aug.comp (op e 0) = 0

namespace AlternatingAugmentedComplex
variable {C : ℕ → Type v} [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
  (L : AlternatingAugmentedComplex (k := k) C)

theorem d_d (i : ℕ) (x : C (i + 2)) : L.d i (L.d (i + 1) x) = 0 :=
  DFunLike.congr_fun (L.d_comp_d i) x

theorem d_op (e : ZMod 2) (i : ℕ) (x : C (i + 1)) :
    L.d i (L.op e (i + 1) x) = L.op e i (L.d i x) :=
  DFunLike.congr_fun (L.d_comp_op e i) x

theorem aug_d (x : C 1) : L.aug (L.d 0 x) = 0 :=
  DFunLike.congr_fun L.aug_comp_d x

theorem aug_op (e : ZMod 2) (x : C 0) : L.aug (L.op e 0 x) = 0 :=
  DFunLike.congr_fun (L.aug_comp_op e) x

/-- A finite alternating sequence with nonzero augmentation cannot terminate
in zero when both target operators are exact in the complementary direction. -/
theorem no_augmented_sequence [Nontrivial k] (d : ℕ)
    (hexact : ∀ (e : ZMod 2) (i : ℕ), i ≤ d →
      LinearMap.ker (L.op e i) = LinearMap.range (L.op (e + 1) i))
    (y : ∀ i, C i) (haug : L.aug (y 0) = 1)
    (hdiff : ∀ i, i ≤ d → L.d i (y (i + 1)) = L.op (i : ZMod 2) i (y i))
    (htop : y (d + 1) = 0) : False := by
  have hdown (j : ℕ) : ∀ i, i + j = d →
      ∃ z : C (i + 1), L.op (i : ZMod 2) i (y i - L.d i z) = 0 := by
    induction j with
    | zero =>
      intro i hi
      have hid : i = d := by omega
      subst i
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, ← hdiff d le_rfl, htop, map_zero]
    | succ j ih =>
      intro i hi
      obtain ⟨z, hz⟩ := ih (i + 1) (by omega)
      have hmem : y (i + 1) - L.d (i + 1) z ∈
          LinearMap.range (L.op (((i + 1 : ℕ) : ZMod 2) + 1) (i + 1)) := by
        rw [← hexact _ _ (by omega), LinearMap.mem_ker]
        exact hz
      obtain ⟨w, hw⟩ := hmem
      have he : (((i + 1 : ℕ) : ZMod 2) + 1) = (i : ZMod 2) := by
        push_cast
        have htwo : (1 : ZMod 2) + 1 = 0 := by decide
        rw [add_assoc, htwo, add_zero]
      rw [he] at hw
      refine ⟨w, ?_⟩
      rw [map_sub, ← L.d_op, ← hdiff i (by omega), ← map_sub, hw,
        sub_sub_cancel, L.d_d]
  obtain ⟨z, hz⟩ := hdown d 0 (by omega)
  have hmem : y 0 - L.d 0 z ∈ LinearMap.range (L.op (0 + 1) 0) := by
    rw [← hexact 0 0 (Nat.zero_le d), LinearMap.mem_ker]
    exact hz
  obtain ⟨w, hw⟩ := hmem
  have hh := congrArg L.aug hw
  rw [L.aug_op, map_sub, haug, L.aug_d, sub_zero] at hh
  exact zero_ne_one hh

end AlternatingAugmentedComplex
end LowDimensionalTopology.Geometry.Auxiliary
