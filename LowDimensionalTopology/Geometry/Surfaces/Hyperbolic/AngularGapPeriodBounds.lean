/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularGapPeriodCost

/-! A full period contributes one copy of the twist displacement at every crossing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Fuchsian Mobius Teichmuller.AngularTwist

local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
variable [ChartedSpace ℂ X] (hp : LiZhongQC.IsUniformization Γ p)
    (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)

include hp hf ho hZ hF in
/-- Use the unchanged original intersection parameters as a competitor. -/
theorem originalClock_gapPeriodCost_le (hn : 0 < n) :
    d.gapPeriodCost F d.originalClockParameter ≤ T + (n : ℝ) * |t| := by
  have ht := d.gapPeriodCost_source
  conv_rhs => rw [← ht]
  have hn' : (n : ℝ) * |t| = ∑ _ : Fin n, |t| := by simp
  rw [hn']
  unfold gapPeriodCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [d.gap_cost_eq hp s hs hf ho hZ t F hF hn]
  let u := d.originalClockParameter
  let a := d.bankShift t
  let c (j : Fin (n + 1)) := stripClock (d.normalizer j)
  have h := dist_triangle4
    (c i.castSucc (u i.castSucc - a i.castSucc)) (c i.castSucc (u i.castSucc))
    (c i.succ (u i.succ)) (c i.succ (u i.succ + a i.succ))
  have hl (j : Fin (n + 1)) : dist (c j (u j - a j)) (c j (u j)) = |t| / 2 := by
    rw [(stripClock_isHGeodesicParam _).1.dist_eq, Real.dist_eq, sub_right_comm,
      sub_self, zero_sub, abs_neg, d.bankShift_abs]
  have hr (j : Fin (n + 1)) : dist (c j (u j)) (c j (u j + a j)) = |t| / 2 := by
    rw [(stripClock_isHGeodesicParam _).1.dist_eq, Real.dist_eq, sub_add_cancel_left,
      abs_neg, d.bankShift_abs]
  rw [hl, hr] at h
  exact h.trans (by simp only [id_eq, c, u]; linarith)

private theorem abs_pair_bank (x y a t : ℝ) (ha : |a| = |t| / 2) :
    |t| ≤ |x - (y - a)| + |x - (y + a)| := by
  have hh := abs_sub_le (x - (y - a)) 0 (x - (y + a))
  rw [show x - (y - a) - (x - (y + a)) = 2 * a by ring, abs_mul, ha, sub_zero,
    zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  linarith

include hp hf ho hZ hF in
/-- Every closed competitor, including the actual deformed axis, pays for
the full twist at each cut up to a uniform loss per crossing. -/
theorem gapPeriodCost_lower (hn : 0 < n)
    (w : Fin (n + 1) → ℝ) (hw : w (Fin.last n) = w 0) :
    (n : ℝ) * |t| ≤ T + d.gapPeriodCost F w + (n : ℝ) * (4 * s + 4) := by
  let u := d.originalClockParameter
  let a := d.bankShift t
  let l (j : Fin (n + 1)) := |u j - (w j - a j)|
  let r (j : Fin (n + 1)) := |u j - (w j + a j)|
  have hr : r (Fin.last n) = r 0 := by
    simp only [r, u, a, hw, d.originalClockParameter_period, d.bankShift_period]
  have he : ∑ i : Fin n, r i.castSucc = ∑ i : Fin n, r i.succ := by
    have h := (Fin.sum_univ_succ r).symm.trans (Fin.sum_univ_castSucc r)
    rw [hr] at h
    linarith
  calc
    (n : ℝ) * |t| = ∑ _ : Fin n, |t| := by simp
    _ ≤ ∑ i : Fin n, (l i.castSucc + r i.castSucc) := Finset.sum_le_sum fun i _ =>
      abs_pair_bank _ _ _ t (d.bankShift_abs t i.castSucc)
    _ = ∑ i : Fin n, (l i.castSucc + r i.succ) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, he]
    _ ≤ T + d.gapPeriodCost F w + (n : ℝ) * (4 * s + 4) := by
      have hsum : (n : ℝ) * (4 * s + 4) = ∑ _ : Fin n, (4 * s + 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      conv_rhs => lhs; lhs; rw [← d.gapPeriodCost_source]
      unfold gapPeriodCost
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [d.gap_cost_eq hp s hs hf ho hZ t F hF hn]
      exact (cuff_gap_displacements_le hp s hs hf _ _ (d.normalizer_mem i.castSucc)
        ((d.trace i.succ).trans hZ) (d.pairwise_disjoint i.castSucc_lt_succ.ne)
        (u i.castSucc) (u i.succ) (w i.castSucc - a i.castSucc) (w i.succ + a i.succ)).trans
          (by simp only [id_eq, u, a]; linarith)

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
