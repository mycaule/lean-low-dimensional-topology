/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Homeomorph.Lemmas

/-! A continuous change of radial variable fixing height zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller


private theorem expNegInvGlue_embedding_nonnegative :
    IsEmbedding (fun x : Ici (0 : ℝ) => expNegInvGlue x.val) := by
  let : PreconnectedSpace (Ici (0 : ℝ)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have hc := (expNegInvGlue.contDiff (n := 1)).continuous.comp
    (show Continuous (Subtype.val : Ici (0 : ℝ) → ℝ) from continuous_subtype_val)
  refine StrictMono.isEmbedding_of_ordConnected ?_ (isPreconnected_range hc).ordConnected
  intro x y h
  change expNegInvGlue x.val < expNegInvGlue y.val
  have hxy : x.val < y.val := h
  have hy : 0 < y.val := lt_of_le_of_lt x.property hxy
  rcases (show 0 ≤ x.val from x.property).eq_or_lt with hx | hx
  · rw [← hx, expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos hy
  · simp only [expNegInvGlue, ite_eq_right hx.not_ge, ite_eq_right hy.not_ge, Real.exp_lt_exp,
      neg_lt_neg_iff, inv_lt_inv₀ hy hx, hxy]

variable {W : Type*} [TopologicalSpace W] (m : W → ℝ)

/-- At a positive reciprocal height r, replace r by exp(-m/r).
At height zero the extension is exactly zero. -/
def exponentialCollarHeight (x : W × Ico (0 : ℝ) 1) : W × Ico (0 : ℝ) 1 :=
  (x.1, ⟨expNegInvGlue (x.2.val / m x.1), expNegInvGlue.nonneg _, by
    by_cases h : x.2.val / m x.1 ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos h]
      exact zero_lt_one
    · rw [expNegInvGlue, ite_eq_right h, Real.exp_lt_one_iff]
      exact neg_neg_of_pos (inv_pos.mpr (lt_of_not_ge h))⟩)

theorem isEmbedding_exponentialCollarHeight (hm : Continuous m) (hp : ∀ w, 0 < m w) :
    IsEmbedding (exponentialCollarHeight m) := by
  let h : W × ℝ → W × ℝ := fun x => (x.1, x.2 / m x.1)
  let k : W × ℝ → W × ℝ := fun x => (x.1, x.2 * m x.1)
  have he : IsEmbedding h := IsEmbedding.of_leftInverse (f := k)
    (fun x => Prod.ext rfl (div_mul_cancel₀ x.2 (hp x.1).ne'))
    (continuous_fst.prodMk (continuous_snd.mul (hm.comp continuous_fst)))
    (continuous_fst.prodMk (continuous_snd.div (hm.comp continuous_fst) fun x => (hp x.1).ne'))
  let H : W × Ico (0 : ℝ) 1 → W × Ici (0 : ℝ) := fun x =>
    (x.1, ⟨x.2.val / m x.1, div_nonneg x.2.property.1 (hp _).le⟩)
  have hH : IsEmbedding H := IsEmbedding.of_comp
    (continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).div
      (hm.comp continuous_fst) fun x => (hp x.1).ne').subtype_mk _))
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).continuous
    (he.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  have he' := (IsEmbedding.id.prodMap expNegInvGlue_embedding_nonnegative).comp hH
  exact IsEmbedding.of_comp (continuous_fst.prodMk (he'.continuous.snd.subtype_mk _))
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).continuous he'

end LowDimensionalTopology.Geometry.Teichmuller
