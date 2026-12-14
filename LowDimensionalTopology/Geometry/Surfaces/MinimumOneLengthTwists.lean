module

public import LowDimensionalTopology.Geometry.Surfaces.MinimumOnePositiveLengths
public import Lean.Elab.Tactic.Omega

/-! The full length-unit twist product, restricted by minimum length one,
is Euclidean of one lower dimension. Tied minimum coordinates are allowed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- All lengths are at least one and at least one length attains one. -/
def HasMinimumOneLength {κ : Type*} (ℓ : κ → Ioi (0 : ℝ)) : Prop :=
  (∀ j, 1 ≤ (ℓ j : ℝ)) ∧ ∃ j, (ℓ j : ℝ) = 1

/-- The genuine finite minimum criterion does not designate a fixed
coordinate as the minimizer. -/
theorem positiveLengthMinimum_eq_one_iff (n : ℕ) (ℓ : Fin (n + 1) → Ioi (0 : ℝ)) :
    positiveLengthMinimum n ℓ = 1 ↔ HasMinimumOneLength ℓ := by
  constructor
  · intro h
    constructor
    · intro j
      calc
        1 = positiveLengthMinimum n ℓ := h.symm
        _ ≤ (ℓ j : ℝ) := Finset.inf'_le _ (Finset.mem_univ j)
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => (ℓ j : ℝ))
      exact ⟨j, hj.symm.trans h⟩
  · rintro ⟨hge, j, hj⟩
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ j)).trans hj.le
    · apply Finset.le_inf'
      intro i _
      exact hge i

set_option backward.isDefEq.respectTransparency false in
/-- The nonempty minimum-one positive length locus is Euclidean. -/
def minimumOnePositiveLengthsHomeomorph (m : ℕ) (hm : 0 < m) :
    {ℓ : Fin m → Ioi (0 : ℝ) // HasMinimumOneLength ℓ} ≃ₜ (Fin (m - 1) → ℝ) := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ hm)
  | succ n =>
      let E : {ℓ : Fin (n + 1) → Ioi (0 : ℝ) // HasMinimumOneLength ℓ} ≃ₜ
          {ℓ : Fin (n + 1) → Ioi (0 : ℝ) // positiveLengthMinimum n ℓ = 1} :=
        (Homeomorph.refl (Fin (n + 1) → Ioi (0 : ℝ))).subtype
          (fun ℓ => (positiveLengthMinimum_eq_one_iff n ℓ).symm)
      exact E.trans (minimumOnePositiveLengthHomeomorph n)

/-- Separate the minimum constraint on the length block from the freely
varying full real twist block, without changing any value. -/
def minimumOneLengthTwistSplit (κ : Type*) :
    {x : (κ → Ioi (0 : ℝ)) × (κ → ℝ) // HasMinimumOneLength x.1} ≃ₜ
      {ℓ : κ → Ioi (0 : ℝ) // HasMinimumOneLength ℓ} × (κ → ℝ) where
  toFun x := (⟨x.val.1, x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

/-- Full real twists retain every degree of freedom after fixing the
minimum positive cuff length to one. -/
def minimumOneLengthTwistHomeomorph (m : ℕ) (hm : 0 < m) :
    {x : (Fin m → Ioi (0 : ℝ)) × (Fin m → ℝ) // HasMinimumOneLength x.1} ≃ₜ
      (Fin (2 * m - 1) → ℝ) := by
  let E := (minimumOneLengthTwistSplit (Fin m)).trans
    ((minimumOnePositiveLengthsHomeomorph m hm).prodCongr (Homeomorph.refl (Fin m → ℝ)))
  let concat : ((Fin (m - 1) → ℝ) × (Fin m → ℝ)) ≃ₜ (Fin ((m - 1) + m) → ℝ) :=
    (Homeomorph.sumPiEquivProdPi (Fin (m - 1)) (Fin m) (fun _ => ℝ)).symm.trans
      (Homeomorph.piCongrLeft (Y := fun _ : Fin ((m - 1) + m) => ℝ) finSumFinEquiv)
  let reindex : (Fin ((m - 1) + m) → ℝ) ≃ₜ (Fin (2 * m - 1) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ : Fin (2 * m - 1) => ℝ) (finCongr (by omega))
  exact (E.trans concat).trans reindex

end LowDimensionalTopology.Geometry.Surfaces
