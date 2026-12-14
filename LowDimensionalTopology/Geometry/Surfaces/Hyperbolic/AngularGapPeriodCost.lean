/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CuffEndpointDisplacements
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeLengthSlope
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ActualMultipleCrossingTwistLength

/-! Compare both costs associated to the same ordered list of crossing lifts. -/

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

/-- Signed displacement of one bank of each cut. -/
def bankShift (t : ℝ) (j : Fin (n + 1)) : ℝ :=
  crossingSpeed d.clock (d.normalizer j) (d.cuts j) * t

theorem bankShift_period (t : ℝ) : d.bankShift t (Fin.last n) = d.bankShift t 0 := by
  simp only [bankShift, d.cuts_last, d.normalizer_last, d.cuts_zero]
  have h := crossingSpeed_period d.clock d.deck (d.normalizer 0) T 0 d.equivariance
  rw [zero_add] at h
  exact congrArg (· * t) h

theorem bankShift_abs (t : ℝ) (j : Fin (n + 1)) : |d.bankShift t j| = |t| / 2 := by
  unfold bankShift
  rcases crossingSpeed_eq_half_or_neg_half d.clock (d.normalizer j) (d.cuts j) with h | h <;>
    rw [h, abs_mul] <;> norm_num <;> ring

/-- Clock parameters of the source geodesic in the actual cut frames. -/
def originalClockParameter (j : Fin (n + 1)) : ℝ := (d.crossing j).choose

theorem originalClockParameter_eq (j : Fin (n + 1)) :
    stripClock (d.normalizer j) (d.originalClockParameter j) = d.clock (d.cuts j) :=
  (d.crossing j).choose_spec

theorem originalClockParameter_period :
    d.originalClockParameter (Fin.last n) = d.originalClockParameter 0 := by
  apply (stripClock_isHGeodesicParam (d.normalizer (Fin.last n))).1.injective
  rw [d.originalClockParameter_eq, d.cuts_last, d.normalizer_last]
  change d.clock T = (d.deck * d.normalizer 0) • imaginaryAxisParam (d.originalClockParameter 0)
  rw [mul_smul]
  change d.clock T = d.deck • stripClock (d.normalizer 0) (d.originalClockParameter 0)
  rw [d.originalClockParameter_eq, d.cuts_zero, ← d.equivariance, zero_add]

/-- Cost of joining consecutive points along the given chain. -/
def gapPeriodCost (F : ℍ → ℍ) (w : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, dist (F (stripClock (d.normalizer i.castSucc) (w i.castSucc)))
    (F (stripClock (d.normalizer i.succ) (w i.succ)))

private theorem telescope_cost (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [(Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)]

theorem gapPeriodCost_source : d.gapPeriodCost id d.originalClockParameter = T := by
  have he (i : Fin n) :
      dist (d.clock (d.cuts i.castSucc)) (d.clock (d.cuts i.succ)) =
        d.cuts i.succ - d.cuts i.castSucc := by
    rw [d.geodesic.1.dist_eq, dist_comm, Real.dist_eq, abs_of_pos
      (sub_pos.mpr (d.cuts.strictMono i.castSucc_lt_succ))]
  simp only [gapPeriodCost, id_eq, d.originalClockParameter_eq, he, telescope_cost d.cuts,
    d.cuts_last, d.cuts_zero, sub_zero]

/-- Every chain closing after a genuine period has at least the target translation length. -/
theorem translationLength_le_gapPeriodCost
    (F : ℍ → ℍ) (E : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = E • F z)
    (htE : 4 < (Matrix.trace E.val) ^ 2)
    (w : Fin (n + 1) → ℝ) (hw : w (Fin.last n) = w 0) :
    LiZhongQC.translationLength E ≤ d.gapPeriodCost F w := by
  let c (j : Fin (n + 1)) := F (stripClock (d.normalizer j) (w j))
  have he : c (Fin.last n) = E • c 0 := by
    simp only [c, stripClock, hw, d.normalizer_last, mul_smul, hequiv]
  have hE := realSLMobius_ne_one_of_trace_sq_gt_four E htE
  have hh := qc_isHyperbolic_of_hTranslationLength_pos E
    (hHyperbolic_translationLength_pos E hE htE)
  rw [liZhong_translationLength_eq_native E hh]
  have hl : hTranslationLength (hSLIsometry E) ≤ dist (c 0) (E • c 0) := by
    change sInf (range (fun z : ℍ => dist z (E • z))) ≤ _
    exact csInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩ ⟨c 0, rfl⟩
  apply hl.trans
  have hs := telescope_cost (fun i => dist (c 0) (c i))
  rw [dist_self, sub_zero, he] at hs
  rw [← hs]
  exact Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mpr (dist_triangle _ _ _)

variable [ChartedSpace ℂ X] (hp : LiZhongQC.IsUniformization Γ p)
    (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)

include hp hf hZ hF ho in
theorem gap_cost_eq (hn : 0 < n) (i : Fin n) (u v : ℝ) :
    dist (F (stripClock (d.normalizer i.castSucc) u)) (F (stripClock (d.normalizer i.succ) v)) =
      dist (stripClock (d.normalizer i.castSucc) (u - d.bankShift t i.castSucc))
        (stripClock (d.normalizer i.succ) (v + d.bankShift t i.succ)) := by
  have hdeck (u v : ℍ) (huv : p u = p v) :
      ∃ B : Deck, (∀ w : ℍ, p (B • w) = p w) ∧ B • u = v := by
    obtain ⟨B, hB, he⟩ := (hp.2.2.2 u v).mp huv
    exact ⟨B, LiZhongQC.s30a_p_smul hp hB, he⟩
  exact hF.adjacent_distance p s hp.1.isLocalHomeomorph hf hs t F ho hdeck d.geodesic
    (d.cuts.strictMono i.castSucc_lt_succ) _ _
    (LiZhongQC.s30a_p_smul hp (d.normalizer_mem _))
    (LiZhongQC.s30a_p_smul hp (d.normalizer_mem _))
    (d.crossing _) (d.crossing _) (d.clock_trace_ne hn _) (d.clock_trace_ne hn _)
    (fun r hr h => d.gap i r hr (hZ.symm ▸ h)) u v

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
