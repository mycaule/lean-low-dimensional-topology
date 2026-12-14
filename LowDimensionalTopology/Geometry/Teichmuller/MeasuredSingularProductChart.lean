/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngContinuity

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredNaturalChartData

/-! A genuine measured chart through each singularity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


open Complex
variable {m : ℕ} {A B : Sheet m} {d : ℝ} {h : OpenPartialHomeomorph X ℂ}
    {G : SingularMeasuredFoliation R}


def principal (m : ℕ) (z : ℂ) := -(orderScale m ^ 2) * z ^ m

def Sheet.natural (A : Sheet m) :=
  A.chart.symm.transHomeomorph (Homeomorph.mulLeft₀ I I_ne_zero)

theorem Sheet.natural_data {z : ℂ} (hz : z ∈ A.chart.target) :
    AnalyticAt ℂ (A.natural : ℂ → ℂ) z ∧
    ∀ᶠ y in 𝓝 z, deriv (A.natural : ℂ → ℂ) y ^ 2 = principal m y := by
  refine ⟨analyticAt_const.mul (A.symm_analytic z hz), ?_⟩
  filter_upwards [A.chart.open_target.mem_nhds hz] with y hy
  change deriv (fun x => I * A.chart.symm x) y ^ 2 = _
  rw [deriv_const_mul _ (A.symm_analytic y hy).differentiableAt, mul_pow, I_sq, neg_one_mul,
    A.symm_deriv hy, principal, neg_mul]

namespace Family

variable (M : Family F G h m d)

theorem on_sheet {w : ℂ} (hw : w ∈ A.domain d) :
    M.convert (A.map w) ∈ A.chart.target ∧
      A.natural (M.convert (A.map w)) = I * M.transform A w := by
  have hr : M.transform A w ∈ A.chart.source := by
    rw [A.source]
    exact A.sector_slit (M.sector hw)
  rw [M.convert_sheet hw, ← A.coe_chart]
  refine ⟨A.chart.map_source hr, ?_⟩
  exact congrArg (I * ·) (A.chart.left_inv hr)

theorem calibrated {g : OpenPartialHomeomorph ℂ ℂ} (hg : (g : ℂ → ℂ) = M.convert)
    {x : X} (hx : x ∈ (h.trans g).source)
    {w : ℂ} (hw : w ∈ A.sector) (hn : ‖w‖ < d) (he : A.map w = h x) :
    ReadsPair F G x ((h.trans g).trans A.natural) := by
  have hm := mem_of_mem_nhds (A.domain_mem hw hn)
  have hx' : x = A.back h w := by
    change x = h.symm (A.map w)
    rw [he, h.left_inv hx.1]
  have hx₀ : (h.trans g) x ∈ A.chart.target := by
    change g (h x) ∈ _
    rw [hg, ← he]
    exact (M.on_sheet hm).1
  let U := A.back h '' A.domain d
  have hU : U ∈ 𝓝 x := by
    have h₁ : A.map '' A.domain d ∈ 𝓝 (A.map w) := by
      rw [← A.coe_chart]
      exact A.chart.image_mem_nhds (A.domain_source hm) (A.domain_mem hw hn)
    rw [hx']
    unfold U Sheet.back
    rw [Set.image_comp]
    exact h.symm.image_mem_nhds (A.fits M.fits hm) h₁
  have hval (y) (hy : y ∈ U) : ((h.trans g).trans A.natural) y =
      I * M.transform A (A.read h y) := by
    obtain ⟨v, hv, rfl⟩ := hy
    change A.natural (g (h (h.symm (A.map v)))) = _
    rw [hg, h.right_inv (A.fits M.fits hv), (A.frame M.fits).inverse hv]
    exact (M.on_sheet hv).2
  refine ⟨⟨hx, hx₀⟩, U, hU, (M.imag A).congr ?_, (M.real A).congr ?_⟩
  · intro y hy z hz
    rw [hval y hy, hval z hz, I_mul_re, I_mul_re, neg_sub_neg, abs_sub_comm]
    rfl
  · intro y hy z hz
    rw [hval y hy, hval z hz, I_mul_im, I_mul_im]
    rfl

include M in
theorem raw (hm : 0 < m) (p : X) (hp : p ∈ h.source) (hp' : h p = 0)
    (hs : h.source ∩ F.atlas.singular = {p}) :
    ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧ RawChart F G e (principal m) := by
  obtain ⟨g, hs', hg⟩ := local_chart_of_injOn (disc_open _ _) M.continuous_convert M.inj
  let e := h.trans g
  have hep : p ∈ e.source := ⟨hp, by change h p ∈ g.source; rw [hs', hp']; exact zero_mem_disc m M.pos⟩
  have hz : e p = 0 := by
    change g (h p) = 0
    rw [hg, hp', M.convert_zero]
  refine ⟨e, hep, fun _ _ => analyticAt_const.mul (analyticAt_id.pow _), ?_, ?_⟩
  · intro x hx
    have hsc : orderScale m ≠ 0 := by
      apply div_ne_zero _ two_ne_zero
      exact_mod_cast (show m + 2 ≠ 0 by omega)
    have heq : x ∈ F.atlas.singular ↔ x = p := by
      have hx' : x ∈ h.source := hx.1
      rw [← Set.mem_singleton_iff, ← hs]
      exact (and_iff_right hx').symm
    rw [heq]
    constructor
    · intro h0
      apply e.injOn hx hep
      rw [hz]
      exact of_not_not fun hne => mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hsc))
        (pow_ne_zero m hne) h0
    · rintro rfl
      rw [principal, hz, zero_pow hm.ne', mul_zero]
  · intro x hx hreg
    have hne : h x ≠ 0 := by
      intro h0
      have heq := h.injOn hx.1 hp (h0.trans hp'.symm)
      apply hreg
      exact (show x ∈ h.source ∩ F.atlas.singular by rw [hs]; exact heq).2
    have hx' : h x ∈ disc m d := hs' ▸ (show h x ∈ g.source from hx.2)
    obtain ⟨A, w, hw, hn, he⟩ := exists_sector_sheet M.pos hx' hne
    have hr := M.calibrated hg hx hw hn he
    exact ⟨A.natural, hr, Sheet.natural_data (A := A) hr.1.2⟩

end Family

theorem hasRawCharts (hF : F.IsNondegenerate) (hG : G.IsNondegenerate)
    (ht : AreTransverseMeasuredFoliations F G) : HasRawCharts F G := by
  intro p
  by_cases hp : p ∈ F.atlas.singular
  · obtain ⟨m, hm, H, hs, hf, hg⟩ := ht.2.2 p hp
    have hp' := hf.2.1
    have h0 := hf.2.2.1
    have hzero : (0 : ℂ) ∈ H.target := h0 ▸ H.map_source hp'
    obtain ⟨r, hr, hfit⟩ := exists_fit m H hzero
    choose P Q hP hQ using fun A : Sheet m => A.profiles hr hfit hF hG hf hg
    let M : Family F G H m r := ⟨hr, hfit, P, Q, hP, hQ⟩
    obtain ⟨e, he, hc⟩ := M.raw hm p hp' h0 hs
    exact ⟨e, principal m, he, hc⟩
  · obtain ⟨e, he, _, hs, hr, hi⟩ := exists_measured_product_chart hF hG ht hp
    refine ⟨e, fun _ => 1, he, fun _ _ => analyticAt_const, ?_, ?_⟩
    · exact fun _ hx => iff_of_false one_ne_zero (hs hx)
    · intro x hx _
      refine ⟨OpenPartialHomeomorph.refl ℂ,
        ⟨⟨hx, mem_univ _⟩, _, e.open_source.mem_nhds hx, hr, hi⟩, analyticAt_id, ?_⟩
      exact Eventually.of_forall fun z => by
        change deriv id z ^ 2 = (1 : ℂ)
        rw [deriv_id, one_pow]

end LowDimensionalTopology.Geometry.Teichmuller.Measured
