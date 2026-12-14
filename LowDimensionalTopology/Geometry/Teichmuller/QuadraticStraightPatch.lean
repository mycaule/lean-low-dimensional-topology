/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.RegularPathClock
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticOrdinaryEndpointRay
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroEndpointRay

/-! From locally straight images to a regular change of clock on the actual plane path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open Metric Auxiliary.RegularArc

variable {f : ℝ → ℂ} {e : ℂ → ℂ} {a b : ℝ}

/-- Choose one of the two orientations of the straight line so the clock
is increasing. -/
theorem increasing_coordinate (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    {A v : ℂ} (hv : v ≠ 0)
    (h : ∀ u ∈ Icc a b, ∃ s : ℝ, f u = A + (s : ℂ) * v) :
    ∃ (w : ℂ) (r : ℝ → ℝ), w ≠ 0 ∧ ContinuousOn r (Icc a b) ∧ MonotoneOn r (Icc a b) ∧
      ∀ u ∈ Icc a b, f u = A + (r u : ℂ) * w := by
  let r := fun u => ((f u - A) / v).re
  have hr (u : ℝ) (hu : u ∈ Icc a b) : f u = A + (r u : ℂ) * v := by
    obtain ⟨s, hs⟩ := h u hu
    simp only [r, hs, add_sub_cancel_left, mul_div_cancel_right₀ _ hv, Complex.ofReal_re]
  have hrc : ContinuousOn r (Icc a b) :=
    Complex.continuous_re.comp_continuousOn ((hc.sub continuousOn_const).div_const _)
  have hri : InjOn r (Icc a b) := by
    intro x hx y hy he
    exact hi hx hy (by rw [hr x hx, hr y hy, he])
  rcases hrc.strictMonoOn_of_injOn_Icc' hab hri with hm | hm
  · exact ⟨v, r, hv, hrc, hm.monotoneOn, hr⟩
  · refine ⟨-v, -r, neg_ne_zero.mpr hv, hrc.neg, ?_, ?_⟩
    · exact fun _ hx _ hy hxy => neg_le_neg (hm.antitoneOn hx hy hxy)
    · intro u hu
      simpa only [Pi.neg_apply, Complex.ofReal_neg, neg_mul_neg] using hr u hu

/-- Local straightness in a regular coordinate is a condition on the
image, even when the original speed vanishes almost everywhere. -/
def StraightWithin (f : ℝ → ℂ) (e : ℂ → ℂ) (t : ℝ) (S : Set ℝ) : Prop :=
  AnalyticAt ℂ e (f t) ∧ deriv e (f t) ≠ 0 ∧
    ∃ A v : ℂ, v ≠ 0 ∧ ∀ᶠ u in 𝓝[S] t, ∃ s : ℝ, e (f u) = A + (s : ℂ) * v

def StraightAt (f : ℝ → ℂ) (e : ℂ → ℂ) (t : ℝ) : Prop := StraightWithin f e t (Icc 0 1)

theorem patch_within {p q t : ℝ} (ht : t ∈ Icc p q)
    (hc : Continuous f) (hi : ∃ V ∈ 𝓝[Icc p q] t, InjOn f V)
    (hs : StraightWithin f e t (Icc p q)) :
    ∃ (a b : ℝ) (A v : ℂ) (r : ℝ → ℝ) (g : ℝ → ℂ),
      p ≤ a ∧ b ≤ q ∧ t ∈ Icc a b ∧ Icc a b ∈ 𝓝[Icc p q] t ∧ v ≠ 0 ∧
      ContinuousOn r (Icc a b) ∧ MonotoneOn r (Icc a b) ∧ EqOn f (g ∘ r) (Icc a b) ∧
      (∀ u ∈ Icc a b, e (f u) = A + (r u : ℂ) * v) ∧
      ∀ s ∈ Icc (r a) (r b), ContDiffAt ℝ ∞ g s ∧ deriv g s ≠ 0 := by
  obtain ⟨he, he', A, w, hw, hline⟩ := hs
  obtain ⟨V, hVo, hV, _, hinj⟩ := s26u_exists_open_injOn he he'
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.mp
    (show {z | z ∈ V ∧ AnalyticAt ℂ e z ∧ deriv e z ≠ 0} ∈ 𝓝 (f t) from
      (show ∀ᶠ z in 𝓝 (f t), z ∈ V from hVo.mem_nhds hV).and
        (he.eventually_analyticAt.and (he.deriv.continuousAt.eventually_ne he')))
  let W := ball (f t) (d / 2)
  have hW : closedBall (f t) (d / 2) ⊆ {z | z ∈ V ∧ AnalyticAt ℂ e z ∧ deriv e z ≠ 0} :=
    (closedBall_subset_ball (half_lt_self hd)).trans hd'
  have hwi : InjOn e (closedBall (f t) (d / 2)) := hinj.mono fun _ hz => (hW hz).1
  obtain ⟨ho, hχ⟩ := psa_inverse (half_pos hd) hwi (fun z hz => (hW hz).2)
  have hwf : ∀ᶠ u in 𝓝[Icc p q] t, f u ∈ W :=
    hc.continuousWithinAt (ball_mem_nhds _ (half_pos hd))
  obtain ⟨J, hJ, hiJ⟩ := hi
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hwf.and hline).and (eventually_mem_set.mpr hJ))
  obtain ⟨x, y, hxy, hmem, hsub'⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  let a := max x p
  let b := min y q
  have hab : Icc a b = Icc x y ∩ Icc p q := Icc_inter_Icc.symm
  have ht' : t ∈ Icc a b := hab.symm ▸ (show t ∈ Icc x y ∩ Icc p q from ⟨hxy, ht⟩)
  have hf (u : ℝ) (hu : u ∈ Icc a b) : f u ∈ W ∧ ∃ s : ℝ, e (f u) = A + (s : ℂ) * w :=
    (hsub ⟨hsub' (hab ▸ hu).1, (hab ▸ hu).2⟩).1
  have hwi' : InjOn e W := hwi.mono ball_subset_closedBall
  have hmaps : MapsTo f (Icc a b) W := fun u hu => (hf u hu).1
  have hec : ContinuousOn e W := fun _ hz =>
    (hW (ball_subset_closedBall hz)).2.1.continuousAt.continuousWithinAt
  have hi' : InjOn f (Icc a b) := hiJ.mono fun _ hu =>
    (hsub ⟨hsub' (hab ▸ hu).1, (hab ▸ hu).2⟩).2
  have hle := ht'.1.trans ht'.2
  obtain ⟨v, r, hv, hr, hm, hform⟩ := increasing_coordinate hle
    (hec.comp hc.continuousOn hmaps) (hwi'.comp hi' hmaps) hw (fun u hu => (hf u hu).2)
  let χ := Function.invFunOn e W
  let B := fun u : ℝ => A + (u : ℂ) * v
  let g := χ ∘ B
  refine ⟨a, b, A, v, r, g, le_max_right _ _, min_le_right _ _, ht', ?_,
    hv, hr, hm, ?_, hform, ?_⟩
  · rw [hab]
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ hmem
  · intro u hu
    change f u = χ (A + (r u : ℂ) * v)
    rw [← hform u hu]
    exact (hwi'.leftInvOn_invFunOn (hmaps hu)).symm
  · intro s hs
    have hs' : B s ∈ e '' W := by
      rw [← ContinuousOn.image_Icc_of_monotoneOn hle hr hm] at hs
      obtain ⟨u, hu, rfl⟩ := hs
      exact ⟨_, hmaps hu, hform u hu⟩
    have ha : ContDiffOn ℂ ∞ χ (e '' W) :=
      (DifferentiableOn.contDiffOn (fun z hz => (hχ z hz).2.2.differentiableAt.differentiableWithinAt)
        ho)
    have hB : HasDerivAt B v s := by
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := by
        exact (hasDerivAt_id' (s : ℂ)).comp_ofReal
      simpa only [one_mul] using (h0.mul_const v).const_add A
    refine ⟨((ha.contDiffAt (ho.mem_nhds hs')).restrict_scalars ℝ).comp s
      (by change ContDiffAt ℝ ∞ (fun u => A + Complex.ofRealCLM u * v) s; fun_prop), ?_⟩
    exact (((hχ _ hs').2.2.comp s hB).deriv.symm ▸
      mul_ne_zero (inv_ne_zero (hW (ball_subset_closedBall (hχ _ hs').1)).2.2) hv)

theorem patch_of_straight {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : Continuous f) (hi : InjOn f (Icc 0 1)) (hs : StraightAt f e t) :
    ∃ (a b : ℝ) (A v : ℂ) (r : ℝ → ℝ) (g : ℝ → ℂ),
      0 ≤ a ∧ b ≤ 1 ∧ t ∈ Icc a b ∧ Icc a b ∈ 𝓝[Icc 0 1] t ∧ v ≠ 0 ∧
      ContinuousOn r (Icc a b) ∧ MonotoneOn r (Icc a b) ∧ EqOn f (g ∘ r) (Icc a b) ∧
      (∀ u ∈ Icc a b, e (f u) = A + (r u : ℂ) * v) ∧
      ∀ s ∈ Icc (r a) (r b), ContDiffAt ℝ 1 g s ∧ deriv g s ≠ 0 := by
  obtain ⟨a, b, A, v, r, g, ha, hb, ht', hn, hv, hr, hm, he, he', hg⟩ :=
    patch_within ht hc ⟨_, self_mem_nhdsWithin, hi⟩ hs
  exact ⟨a, b, A, v, r, g, ha, hb, ht', hn, hv, hr, hm, he, he',
    fun s h => ⟨(hg s h).1.of_le (by simp), (hg s h).2⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
