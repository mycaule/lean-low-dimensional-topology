module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Positive length vectors with minimum one are Euclidean: take logarithmic
ratios to one fixed length, then normalize their common minimum to zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual minimum of the complete nonempty labelled length vector. -/
def positiveLengthMinimum (n : ℕ) (ℓ : Fin (n + 1) → Ioi (0 : ℝ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => (ℓ j : ℝ))

/-- Extend the logarithmic ratios by a zero anchor. -/
def minimumLengthAnchor {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cases 0 v

/-- The common minimum of the anchored logarithmic ratios. -/
def minimumLengthAnchorMin {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (minimumLengthAnchor v)

/-- Each anchored logarithmic coordinate is continuous. -/
theorem continuous_minimumLengthAnchor {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun v : Fin n → ℝ => minimumLengthAnchor v j) := by
  refine Fin.cases ?_ ?_ j
  · exact continuous_const
  · intro i
    exact continuous_apply i

/-- The finite minimum of the anchored logarithmic coordinates is continuous. -/
theorem continuous_minimumLengthAnchorMin {n : ℕ} :
    Continuous (minimumLengthAnchorMin (n := n)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty (fun j _ => continuous_minimumLengthAnchor j)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine minimum-one length section is Euclidean of one lower
dimension. No coordinate is required to be a distinguished minimizer. -/
def minimumOnePositiveLengthHomeomorph (n : ℕ) :
    {ℓ : Fin (n + 1) → Ioi (0 : ℝ) // positiveLengthMinimum n ℓ = 1} ≃ₜ (Fin n → ℝ) where
  toFun x i := Real.log (x.val i.succ : ℝ) - Real.log (x.val 0 : ℝ)
  invFun v := ⟨fun j => ⟨Real.exp (minimumLengthAnchor v j - minimumLengthAnchorMin v), Real.exp_pos _⟩, by
    change Finset.univ.inf' Finset.univ_nonempty
      (fun j => Real.exp (minimumLengthAnchor v j - minimumLengthAnchorMin v)) = 1
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (minimumLengthAnchor v)
    apply le_antisymm
    · calc
        Finset.univ.inf' Finset.univ_nonempty
            (fun j => Real.exp (minimumLengthAnchor v j - minimumLengthAnchorMin v)) ≤
            Real.exp (minimumLengthAnchor v j - minimumLengthAnchorMin v) := Finset.inf'_le _ hj
        _ = 1 := by rw [← he]; simp only [minimumLengthAnchorMin, sub_self, Real.exp_zero]
    · apply Finset.le_inf'
      intro i hi
      exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr (Finset.inf'_le _ hi))⟩
  left_inv x := by
    let v : Fin n → ℝ := fun i => Real.log (x.val i.succ : ℝ) - Real.log (x.val 0 : ℝ)
    have hge (j : Fin (n + 1)) : 1 ≤ (x.val j : ℝ) := by
      calc
        1 = positiveLengthMinimum n x.val := x.property.symm
        _ ≤ (x.val j : ℝ) := Finset.inf'_le _ (Finset.mem_univ j)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j => (x.val j : ℝ))
    have hzero : (x.val j₀ : ℝ) = 1 := hj₀.symm.trans x.property
    have hav (j : Fin (n + 1)) :
        minimumLengthAnchor v j = Real.log (x.val j : ℝ) - Real.log (x.val 0 : ℝ) := by
      refine Fin.cases ?_ ?_ j
      · simp only [minimumLengthAnchor, Fin.cases_zero, sub_self]
      · intro i
        rfl
    have hm : minimumLengthAnchorMin v = -Real.log (x.val 0 : ℝ) := by
      apply le_antisymm
      · have h := Finset.inf'_le (minimumLengthAnchor v) (Finset.mem_univ j₀)
        change minimumLengthAnchorMin v ≤ minimumLengthAnchor v j₀ at h
        simpa only [hav, hzero, Real.log_one, zero_sub] using h
      · apply Finset.le_inf'
        intro j _
        rw [hav]
        linarith [Real.log_nonneg (hge j)]
    apply Subtype.ext
    funext j
    apply Subtype.ext
    change Real.exp (minimumLengthAnchor v j - minimumLengthAnchorMin v) = (x.val j : ℝ)
    rw [hm, hav, sub_neg_eq_add, sub_add_cancel]
    exact Real.exp_log (x.val j).property
  right_inv v := by
    funext i
    change Real.log (Real.exp (minimumLengthAnchor v i.succ - minimumLengthAnchorMin v)) -
      Real.log (Real.exp (minimumLengthAnchor v 0 - minimumLengthAnchorMin v)) = v i
    simp only [Real.log_exp, minimumLengthAnchor, Fin.cases_succ, Fin.cases_zero]
    ring
  continuous_toFun := continuous_pi fun i =>
    (((continuous_subtype_val.comp ((continuous_apply i.succ).comp continuous_subtype_val)).log
      (fun x => ne_of_gt (x.val i.succ).property)).sub
      ((continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)).log
        (fun x => ne_of_gt (x.val 0).property)))
  continuous_invFun := (continuous_pi fun j =>
    ((Real.continuous_exp.comp
      ((continuous_minimumLengthAnchor j).sub continuous_minimumLengthAnchorMin)).subtype_mk _)).subtype_mk _

end LowDimensionalTopology.Geometry.Surfaces
