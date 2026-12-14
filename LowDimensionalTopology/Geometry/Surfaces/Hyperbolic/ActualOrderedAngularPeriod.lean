/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularOrderedPeriodIntersections
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.PositiveTranslationLength
public import Mathlib.Algebra.BigOperators.Fin

/-! The ordered actual cuff intersections divide one true target-axis period
into segments whose lengths sum to that full period exactly. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane BigOperators
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Fuchsian Mobius Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

/-- The actual source clocks at all successive cuffs, including the repeated
last clock, realize the full target translation length with no excess. -/
theorem exists_ordered_deformed_period_clocks [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (E : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = E • F z)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (htE : 4 < (Matrix.trace E.val) ^ 2) :
    ∃ w : Fin (n + 1) → ℝ, w (Fin.last n) = w 0 ∧
      (∑ j : Fin n,
        dist (F (stripClock (d.normalizer j.castSucc) (w j.castSucc)))
          (F (stripClock (d.normalizer j.succ) (w j.succ)))) = LiZhongQC.translationLength E := by
  obtain ⟨δ, hδ, _, r, w, hmono, hr0, hrn, hclock, hw⟩ :=
    d.exists_ordered_deformed_axis_intersections hn hp s hs t F hF E hequiv hD htD htE
  refine ⟨w, hw, ?_⟩
  have hsum : (∑ j : Fin n,
      dist (F (stripClock (d.normalizer j.castSucc) (w j.castSucc)))
        (F (stripClock (d.normalizer j.succ) (w j.succ)))) = hTranslationLength (hSLIsometry E) := by
    calc
      (∑ j : Fin n,
        dist (F (stripClock (d.normalizer j.castSucc) (w j.castSucc)))
          (F (stripClock (d.normalizer j.succ) (w j.succ)))) =
          ∑ j : Fin n, (r j.succ - r j.castSucc) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hclock, hclock, hδ.1.dist_eq, Real.dist_eq]
            have hj : j.castSucc ≤ j.succ := by change j.val ≤ j.val + 1; omega
            rw [abs_of_nonpos (sub_nonpos.mpr (hmono hj))]
            ring
      _ = r (Fin.last n) - r 0 := by
        rw [Finset.sum_sub_distrib]
        have hleft := Fin.sum_univ_succ r
        have hright := Fin.sum_univ_castSucc r
        linarith
      _ = hTranslationLength (hSLIsometry E) := by rw [hrn, hr0, sub_zero]
  have hE := realSLMobius_ne_one_of_trace_sq_gt_four E htE
  have hEhyp := qc_isHyperbolic_of_hTranslationLength_pos E
    (hHyperbolic_translationLength_pos E hE htE)
  exact hsum.trans (liZhong_translationLength_eq_native E hEhyp).symm

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
