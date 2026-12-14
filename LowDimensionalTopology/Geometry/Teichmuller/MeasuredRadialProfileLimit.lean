/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngRadialMass

/-! Limits of the radial length laws and compatibility of the signed measured profiles. -/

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

theorem Profile.pos (P : Profile d) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc (-d) d) :
    0 < P x ↔ 0 < x := by
  simpa only [P.zero] using P.mono.lt_iff_lt (show (0 : ℝ) ∈ Icc (-d) d from
    ⟨neg_nonpos.mpr hd.le, hd.le⟩) hx

theorem Profile.neg (P : Profile d) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc (-d) d) :
    P x < 0 ↔ x < 0 := by
  simpa only [P.zero] using P.mono.lt_iff_lt hx (show (0 : ℝ) ∈ Icc (-d) d from
    ⟨neg_nonpos.mpr hd.le, hd.le⟩)

theorem Profile.mul_pos (P : Profile d) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc (-d) d)
    {k : ℝ} (hk : k = 1 ∨ k = -1) : 0 < k * P x ↔ 0 < k * x := by
  rcases hk with rfl | rfl
  · simpa only [one_mul] using P.pos hd hx
  · simpa only [neg_one_mul, neg_pos] using P.neg hd hx

theorem Profile.limit (P : Profile d) (hd : 0 < d) (w : ℝ) :
    Tendsto (fun r : ℝ => |P w - P (r * w)|) (𝓝[>] 0) (𝓝 |P w|) := by
  have h0 : ContinuousAt P 0 :=
    P.continuous.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hd) hd)
  have h : Tendsto (fun r : ℝ => r * w) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0 : ℝ))).continuousWithinAt
      (s := Ioi 0) |>.tendsto.mul_const w
  simpa only [P.zero, sub_zero, Function.comp_def] using (tendsto_const_nhds (x := P w) |>.sub (h0.tendsto.comp h)).abs

theorem Sheet.radial_profile (hd : 0 < d) (hfit : Sheet.Fits (m := m) h d)
    {w v : ℂ} (hw : w ∈ A.domain d) (hv : v ∈ B.domain d)
    (he : A.map w = B.map v) (L : ℂ →L[ℝ] ℝ)
    {P Q : Profile d} (hP : Calibrated F (fun x => P (L (A.read h x))) (A.back h '' A.domain d))
    (hQ : Calibrated F (fun x => Q (L (B.read h x))) (B.back h '' B.domain d))
    (hL : ∀ z ∈ square d, L z ∈ Icc (-d) d)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hsv : w = s • v) :
    P (L w) = s * Q (L v) := by
  have he' : L w = s * L v := by rw [hsv, map_smul, smul_eq_mul]
  by_cases h0 : L v = 0
  · rw [he', h0, mul_zero, P.zero, Q.zero, mul_zero]
  have hn : L w ≠ 0 := by
    rw [he']
    exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) h0
  have ha : |P (L w)| = |Q (L v)| := by
    refine tendsto_nhds_unique_of_eventuallyEq (P.limit hd _) (Q.limit hd _) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    exact radial_mass hfit hw hv he L hP hQ hL hn h0 hr
  have hab : |P (L w)| = |s * Q (L v)| := by
    rw [ha, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul]
  have hpos : 0 < P (L w) ↔ 0 < s * Q (L v) := by
    rw [P.pos hd (hL _ hw.1), he', Q.mul_pos hd (hL _ hv.1) hs]
  by_cases hh : 0 < P (L w)
  · rwa [abs_of_pos hh, abs_of_pos (hpos.mp hh)] at hab
  · rwa [abs_of_nonpos (le_of_not_gt hh), abs_of_nonpos (le_of_not_gt (mt hpos.mpr hh)),
      neg_inj] at hab

end LowDimensionalTopology.Geometry.Teichmuller.Measured
