/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.RegularArcVariation

public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Smoothness up to endpoints of the variation parametrization of a regular image arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace LowDimensionalTopology.Geometry.Auxiliary.RegularArc

variable {a b : ℝ} {r : ℝ → ℝ}

/-- A coordinate evolving by a smooth scalar ODE on the open interval
is smooth up to both endpoints if its image stays in the regular set. -/
theorem smooth_coordinate_of_ode (hab : a < b) (hr : ContinuousOn r (Icc a b))
    (F : ℝ → ℝ) (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ F (r x))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt r (F (r x)) x) :
    ContDiffOn ℝ ∞ r (Icc a b) := by
  have hdiff : DifferentiableOn ℝ r (Ioo a b) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have hder (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt r (F (r x)) (Icc a b) x := by
    have hcont : ∀ y ∈ closure (Ioo a b), ContinuousWithinAt r (Ioo a b) y := by
      rw [closure_Ioo hab.ne]
      exact fun y hy => (hr y hy).mono Ioo_subset_Icc_self
    have ht : Tendsto (fun y => F (r y)) (𝓝[Ioo a b] x) (𝓝 (F (r x))) :=
      (hF x hx).continuousAt.tendsto.comp ((hr x hx).mono Ioo_subset_Icc_self)
    have ht' : Tendsto (fun y => fderiv ℝ r y) (𝓝[Ioo a b] x)
        (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (F (r x)))) := by
      have hlin : Continuous (fun y : ℝ => ContinuousLinearMap.toSpanSingleton ℝ y) := by
        change Continuous (fun y : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight y)
        fun_prop
      refine (hlin.continuousAt.tendsto.comp ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hd y hy).hasFDerivAt.fderiv.symm
    have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff (convex_Ioo _ _) isOpen_Ioo
      hcont ht'
    rwa [closure_Ioo hab.ne] at h
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hr
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun x hx => (hder x hx).differentiableWithinAt, by simp, ?_⟩
    have hs : ContDiffOn ℝ n (F ∘ r) (Icc a b) := fun x hx =>
      ((hF x hx).of_le (by simp)).comp_contDiffWithinAt x (ih x hx)
    exact hs.congr fun x hx => (hder x hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- The regular image parameter is smooth up to the endpoints in the
normalized variation clock, even on one side of a quadratic zero. -/
theorem smooth_of_variation {f g : ℝ → ℂ} (hBV : BoundedVariationOn f (Icc 0 1))
    {l : ℝ} (hl : 0 < l) (hlength : ∀ u ∈ Icc (0 : ℝ) 1,
      variationOnFromTo f (Icc 0 1) 0 u = l * u)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hf : EqOn f (g ∘ r) (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hm : MonotoneOn r (Icc a b))
    (hg : ∀ u ∈ Icc (r a) (r b), ContDiffAt ℝ ∞ g u ∧ deriv g u ≠ 0) :
    ContDiffOn ℝ ∞ f (Icc a b) := by
  by_cases hab : a < b
  · have hmem : MapsTo r (Icc a b) (Icc (r a) (r b)) := by
      rw [← ContinuousOn.image_Icc_of_monotoneOn hab.le hr hm]
      exact mapsTo_image _ _
    have hG : ContDiffOn ℝ ∞ g (Icc (r a) (r b)) := fun u hu => (hg u hu).1.contDiffWithinAt
    refine (hG.comp (smooth_coordinate_of_ode hab hr
      (fun u => (‖deriv g u‖ / l)⁻¹) ?_ ?_) hmem).congr hf
    · intro x hx
      obtain ⟨hs, hn⟩ := hg _ (hmem hx)
      have hd : ContDiffAt ℝ ∞ (deriv g) (r x) := hs.derivWithin le_rfl
      exact ((hd.norm ℝ hn).div_const _).inv
        (div_ne_zero (norm_ne_zero_iff.mpr hn) hl.ne')
    · exact fun x hx => derivative_coordinate_eq hBV hl hlength ha hb hf hr hm
        (fun u hu => ⟨(hg u hu).1.of_le (by simp), (hg u hu).2⟩) hx
  · have he : EqOn f (fun _ => f a) (Icc a b) := by
      intro u hu
      exact congrArg f (le_antisymm (hu.2.trans (not_lt.mp hab)) hu.1)
    exact contDiffOn_const.congr he

theorem boundedVariation_pieces {n : ℕ} (τ : Fin (n + 1) → ℝ)
    (hτ : StrictMono τ) {f : ℝ → ℂ}
    (h : ∀ i : Fin n, BoundedVariationOn f (Icc (τ i.castSucc) (τ i.succ))) :
    BoundedVariationOn f (Icc (τ 0) (τ (Fin.last n))) := by
  have hall (i : Fin (n + 1)) : BoundedVariationOn f (Icc (τ 0) (τ i)) := by
    induction i using Fin.induction with
    | zero => simp [BoundedVariationOn]
    | succ i ih =>
      have he := eVariationOn.Icc_add_Icc f (s := univ)
        (hτ.monotone (Fin.zero_le i.castSucc)) (hτ.monotone (Fin.castSucc_le_succ i)) (mem_univ _)
      simp only [univ_inter] at he
      change eVariationOn f _ ≠ ⊤
      rw [← he]
      exact ENNReal.add_ne_top.mpr ⟨ih, h i⟩
  exact hall _

end LowDimensionalTopology.Geometry.Auxiliary.RegularArc
