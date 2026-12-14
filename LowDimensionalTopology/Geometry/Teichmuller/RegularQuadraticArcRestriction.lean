/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularQuadraticInverseArc

/-! Restriction and reversal of actual regular quadratic sides preserve
their nonzero endpoint derivatives and true phase. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open LiZhongQC

/-- A regular smooth quadratic side, including its two one-sided endpoint velocities. -/
def IsRegularQuadraticArc (φ : ℂ → ℂ) (c : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, derivWithin c (Icc 0 1) t ≠ 0) ∧
    IsPhiStraightArc φ c 0 1

/-- Every nondegenerate affine restriction, including reversal, is the same
actual regular side on precisely the corresponding closed subinterval. -/
theorem IsRegularQuadraticArc.affine
    {φ : ℂ → ℂ} {c : ℝ → ℂ} (hc : IsRegularQuadraticArc φ c)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hne : a ≠ b) :
    let f : ℝ → ℂ := c ∘ AffineMap.lineMap a b
    IsRegularQuadraticArc φ f ∧ f 0 = c a ∧ f 1 = c b ∧
      f '' Icc (0 : ℝ) 1 = c '' uIcc a b := by
  let A : ℝ → ℝ := AffineMap.lineMap a b
  let f : ℝ → ℂ := c ∘ A
  have hL : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : A t ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).segment_subset ha hb (lineMap_mem_segment ℝ a b ht)
  have hAint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : A t ∈ Ioo (0 : ℝ) 1 := by
    rw [show A t = a + (b - a) * t by
      dsimp only [A]; rw [AffineMap.lineMap_apply_ring']; ring]
    rcases lt_or_gt_of_ne hne with hab | hba
    · constructor <;> nlinarith [ha.1, hb.2, mul_pos (sub_pos.mpr hab) ht.1,
        mul_pos (sub_pos.mpr hab) (sub_pos.mpr ht.2)]
    · constructor <;> nlinarith [hb.1, ha.2, mul_pos (sub_pos.mpr hba) ht.1,
        mul_pos (sub_pos.mpr hba) (sub_pos.mpr ht.2)]
  have hAsm : ContDiff ℝ ∞ A := by
    change ContDiff ℝ ∞ (fun t : ℝ => t * (b - a) + a)
    fun_prop
  have hreg : IsRegularQuadraticArc φ f := by
    refine ⟨hc.1.comp hAsm.contDiffOn hA, ?_, ?_, ?_⟩
    · intro s hs t ht heq
      have hh := hc.2.1 (hA s hs) (hA t ht) heq
      exact AffineMap.lineMap_injective ℝ hne hh
    · intro t ht
      have hdC := (hc.1.differentiableOn (by simp) (A t) (hA t ht)).hasDerivWithinAt
      have hdA : HasDerivWithinAt A (b - a) (Icc (0 : ℝ) 1) t :=
        AffineMap.hasDerivAt_lineMap.hasDerivWithinAt
      have hdF := hdC.scomp t hdA (fun u hu => hA u hu)
      rw [hdF.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact smul_ne_zero hL (hc.2.2.1 _ (hA t ht))
    · obtain ⟨θ, hθ⟩ := hc.2.2.2
      refine ⟨θ, ?_⟩
      intro t ht
      obtain ⟨hdC, hdne, hφne, hphase⟩ := hθ (A t) (hAint t ht)
      have hdA : HasDerivAt A (b - a) t := AffineMap.hasDerivAt_lineMap
      have hdF := hdC.hasDerivAt.scomp t hdA
      have hdf : deriv f t = ((b - a : ℝ) : ℂ) * (deriv c (A t)) := by
        simpa only [smul_eq_mul, Complex.real_smul] using hdF.deriv
      refine ⟨hdF.differentiableAt, by
        rw [hdf]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hL) hdne, ?_, ?_⟩
      · rw [hdf, mul_pow]
        have he : φ (f t) * (((b - a : ℝ) : ℂ) ^ 2 * deriv c (A t) ^ 2) =
            (((b - a : ℝ) : ℂ) ^ 2) * (φ (c (A t)) * deriv c (A t) ^ 2) := by
          dsimp only [f, Function.comp_apply]
          ring
        rw [he]
        exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL)) hφne
      · rw [hdf, mul_pow]
        have he : φ (f t) * (((b - a : ℝ) : ℂ) ^ 2 * deriv c (A t) ^ 2) *
              Complex.exp (-(θ : ℂ) * Complex.I) =
            ((((b - a) ^ 2 : ℝ) : ℂ)) *
              (φ (c (A t)) * deriv c (A t) ^ 2 * Complex.exp (-(θ : ℂ) * Complex.I)) := by
          dsimp only [f, Function.comp_apply]
          push_cast
          ring
        rw [he, Complex.arg_real_mul _ (sq_pos_of_ne_zero hL)]
        exact hphase
  refine ⟨hreg, ?_, ?_, ?_⟩
  · exact congrArg c (AffineMap.lineMap_apply_zero a b)
  · exact congrArg c (AffineMap.lineMap_apply_one a b)
  · change (c ∘ A) '' Icc (0 : ℝ) 1 = _
    rw [Set.image_comp, ← segment_eq_image_lineMap, segment_eq_uIcc]

/-- Increasing restriction retains the actual orientation and closed interval. -/
theorem IsRegularQuadraticArc.restrict
    {φ : ℂ → ℂ} {c : ℝ → ℂ} (hc : IsRegularQuadraticArc φ c)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    let f : ℝ → ℂ := c ∘ AffineMap.lineMap a b
    IsRegularQuadraticArc φ f ∧ f 0 = c a ∧ f 1 = c b ∧
      f '' Icc (0 : ℝ) 1 = c '' Icc a b := by
  simpa only [uIcc_of_le hab.le] using
    hc.affine ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab.ne

/-- Reversing a regular side retains its actual trace and true quadratic phase. -/
theorem IsRegularQuadraticArc.reverse
    {φ : ℂ → ℂ} {c : ℝ → ℂ} (hc : IsRegularQuadraticArc φ c) :
    IsRegularQuadraticArc φ (fun t => c (1 - t)) ∧
      (fun t => c (1 - t)) '' Icc (0 : ℝ) 1 = c '' Icc 0 1 := by
  have h := hc.affine (a := 1) (b := 0) ⟨zero_le_one, le_rfl⟩
    ⟨le_rfl, zero_le_one⟩ one_ne_zero
  have heq : (c ∘ AffineMap.lineMap (1 : ℝ) 0) = (fun t => c (1 - t)) := by
    funext t
    simp only [Function.comp_apply, AffineMap.lineMap_apply_ring']
    congr 1
    ring
  rw [heq] at h
  exact ⟨h.1, by simpa using h.2.2.2⟩

end LowDimensionalTopology.Geometry.Teichmuller
