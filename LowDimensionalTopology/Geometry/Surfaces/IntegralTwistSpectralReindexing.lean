module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! Fixed spectral reindexings for unit length-scaled twist translations
extend to all integer twist vectors, without requiring the chosen class
permutations to commute outside the given spectral family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Integer twists translate the full real twists by the corresponding
integer multiple of the unchanged positive length in each coordinate. -/
def integerLengthTwistShift {κ : Type*} (v : κ → ℤ)
    (x : (κ → Ioi (0 : ℝ)) × (κ → ℝ)) : (κ → Ioi (0 : ℝ)) × (κ → ℝ) :=
  (x.1, fun j => x.2 j + (v j : ℝ) * (x.1 j : ℝ))

@[simp] theorem integerLengthTwistShift_zero {κ : Type*}
    (x : (κ → Ioi (0 : ℝ)) × (κ → ℝ)) : integerLengthTwistShift 0 x = x := by
  apply Prod.ext
  · rfl
  · funext j
    simp [integerLengthTwistShift]

/-- The integer vectors compose by addition, including their signs. -/
theorem integerLengthTwistShift_add {κ : Type*} (u v : κ → ℤ)
    (x : (κ → Ioi (0 : ℝ)) × (κ → ℝ)) :
    integerLengthTwistShift (u + v) x = integerLengthTwistShift u (integerLengthTwistShift v x) := by
  apply Prod.ext
  · rfl
  · funext j
    simp only [integerLengthTwistShift, Pi.add_apply, Int.cast_add]
    ring

/-- A single integer coordinate has the literal update formula. -/
theorem integerLengthTwistShift_single {κ : Type*} [DecidableEq κ]
    (j : κ) (n : ℤ) (x : (κ → Ioi (0 : ℝ)) × (κ → ℝ)) :
    integerLengthTwistShift (Pi.single j n) x =
      (x.1, Function.update x.2 j (x.2 j + (n : ℝ) * (x.1 j : ℝ))) := by
  apply Prod.ext
  · rfl
  · funext k
    by_cases hk : k = j
    · subst k
      simp [integerLengthTwistShift]
    · simp [integerLengthTwistShift, Pi.single_apply, hk]

/-- One fixed index permutation works for all length and real twist
vectors, and for all testing coordinates, under the given integer shear. -/
def HasIntegralTwistReindexing {κ β γ : Type*}
    (F : ((κ → Ioi (0 : ℝ)) × (κ → ℝ)) → β → γ) (v : κ → ℤ) : Prop :=
  ∃ σ : Equiv.Perm β, ∀ x b, F (integerLengthTwistShift v x) b = F x (σ b)

theorem hasIntegralTwistReindexing_zero {κ β γ : Type*}
    (F : ((κ → Ioi (0 : ℝ)) × (κ → ℝ)) → β → γ) : HasIntegralTwistReindexing F 0 := by
  exact ⟨Equiv.refl _, fun x b => by rw [integerLengthTwistShift_zero]; rfl⟩

/-- Composition requires no commutativity assumption on the selected
free-class permutations. -/
theorem HasIntegralTwistReindexing.add {κ β γ : Type*}
    {F : ((κ → Ioi (0 : ℝ)) × (κ → ℝ)) → β → γ} {u v : κ → ℤ}
    (hu : HasIntegralTwistReindexing F u) (hv : HasIntegralTwistReindexing F v) :
    HasIntegralTwistReindexing F (u + v) := by
  obtain ⟨σ, hσ⟩ := hu
  obtain ⟨ρ, hρ⟩ := hv
  refine ⟨σ.trans ρ, fun x b => ?_⟩
  rw [integerLengthTwistShift_add, hσ, hρ]
  rfl

/-- Reversing a translation uses the same fixed inverse permutation. -/
theorem HasIntegralTwistReindexing.neg {κ β γ : Type*}
    {F : ((κ → Ioi (0 : ℝ)) × (κ → ℝ)) → β → γ} {v : κ → ℤ}
    (hv : HasIntegralTwistReindexing F v) : HasIntegralTwistReindexing F (-v) := by
  obtain ⟨σ, hσ⟩ := hv
  refine ⟨σ.symm, fun x b => ?_⟩
  have h := hσ (integerLengthTwistShift (-v) x) (σ.symm b)
  rw [← integerLengthTwistShift_add, add_neg_cancel, integerLengthTwistShift_zero,
    σ.apply_symm_apply] at h
  exact h.symm

/-- The integer shifts admitting a common fixed spectral reindexing
form a genuine additive subgroup. -/
def integralTwistReindexingSubgroup {κ β γ : Type*}
    (F : ((κ → Ioi (0 : ℝ)) × (κ → ℝ)) → β → γ) : AddSubgroup (κ → ℤ) where
  carrier := {v | HasIntegralTwistReindexing F v}
  zero_mem' := hasIntegralTwistReindexing_zero F
  add_mem' := fun hu hv => hu.add hv
  neg_mem' := fun hv => hv.neg

/-- Fixed reindexings for the individual positive unit shifts suffice
for every integer vector on a finite labelled coordinate family. -/
theorem hasIntegralTwistReindexing_of_units {κ β γ : Type*} [Fintype κ] [DecidableEq κ]
    (F : ((κ → Ioi (0 : ℝ)) × (κ → ℝ)) → β → γ)
    (h : ∀ j, HasIntegralTwistReindexing F (Pi.single j 1)) (v : κ → ℤ) :
    HasIntegralTwistReindexing F v := by
  classical
  let S := integralTwistReindexingSubgroup F
  have hsingle (j : κ) : Pi.single j (v j) ∈ S := by
    have hj := S.zsmul_mem (h j) (v j)
    have he : (v j) • (Pi.single j 1 : κ → ℤ) = Pi.single j (v j) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp
      · simp [hi]
    exact he ▸ hj
  have hsum (I : Finset κ) : (∑ j ∈ I, Pi.single j (v j)) ∈ S := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using S.zero_mem
    | @insert j I hj ih =>
        rw [Finset.sum_insert hj]
        exact S.add_mem (hsingle j) ih
  have he : (∑ j : κ, Pi.single j (v j)) = v := by
    funext j
    simp
  exact he ▸ hsum Finset.univ

/-- The sign of the initial genuine full turn can be removed by choosing
its fixed inverse class permutation when necessary. -/
theorem hasIntegralTwistReindexing_unit_of_signed {κ β γ : Type*} [DecidableEq κ]
    (F : ((κ → Ioi (0 : ℝ)) × (κ → ℝ)) → β → γ) (j : κ)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (σ : Equiv.Perm β)
    (h : ∀ (ℓ : κ → Ioi (0 : ℝ)) (τ : κ → ℝ) (b : β),
      F (ℓ, Function.update τ j (τ j + ε * (ℓ j : ℝ))) b = F (ℓ, τ) (σ b)) :
    HasIntegralTwistReindexing F (Pi.single j 1) := by
  rcases hε with rfl | rfl
  · refine ⟨σ, fun x b => ?_⟩
    simpa only [integerLengthTwistShift_single, Int.cast_one] using h x.1 x.2 b
  · have hn : HasIntegralTwistReindexing F (Pi.single j (-1)) := by
      refine ⟨σ, fun x b => ?_⟩
      simpa only [integerLengthTwistShift_single, Int.cast_neg, Int.cast_one] using h x.1 x.2 b
    simpa only [← Pi.single_neg, neg_neg] using hn.neg

end LowDimensionalTopology.Geometry.Surfaces
