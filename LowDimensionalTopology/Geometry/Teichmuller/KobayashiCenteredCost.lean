/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LiteralKobayashiExtendedCore
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.Geodesic

/-! Subdivision of the full-log centered estimate without loss in the infinitesimal constant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore
open Surfaces Hyperbolic Filter Metric
open scoped ENNReal NNReal Complex.UnitDisc


def radius (x : ℝ) := (Real.exp x - 1) / (Real.exp x + 1)
def cost (x : ℝ) := Real.log ((1 + 3 * radius x) / (1 - 3 * radius x))

@[simp] theorem radius_zero : radius 0 = 0 := by simp [radius]
@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]

theorem radius_deriv : HasDerivAt radius (1/2) 0 := by
  have he := Real.hasDerivAt_exp 0
  convert (he.sub_const 1).div (he.add_const 1) (by norm_num) using 1
  · rfl
  · norm_num

theorem cost_deriv : HasDerivAt cost 3 0 := by
  have ht := radius_deriv.const_mul 3
  have hd := ((ht.const_add 1).div (ht.const_sub 1) (by simp)).log (by simp)
  convert hd using 1
  · rfl
  · norm_num

theorem small_cost {k : ℝ} (hk : 3 < k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 ≤ d → d < δ → radius d < 1/3 ∧ cost d ≤ k * d := by
  have hr : ∀ᶠ x in 𝓝 (0 : ℝ), radius x < 1/3 :=
    radius_deriv.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have ht := (hasDerivAt_iff_tendsto_slope.mp cost_deriv).eventually (gt_mem_nhds hk)
  rw [eventually_nhdsWithin_iff] at ht
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp (hr.and ht)
  refine ⟨δ, hd, fun z hz hδ => ?_⟩
  obtain ⟨ha, hb⟩ := h (y := z) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hz])
  refine ⟨ha, ?_⟩
  rcases hz.eq_or_lt with h0 | h0
  · simp [← h0]
  have he := hb (show z ∈ ({0} : Set ℝ)ᶜ from h0.ne')
  rw [slope_def_field, cost_zero, sub_zero, sub_zero] at he
  exact ((div_lt_iff₀ h0).mp he).le

theorem midpoint (z w : ℍ) :
    ∃ m : ℍ, dist z m = dist z w / 2 ∧ dist m w = dist z w / 2 := by
  by_cases h : z = w
  · exact ⟨z, by simp [h]⟩
  obtain ⟨L, hz, hw⟩ := exists_halfPlaneLine_through z w h
  obtain ⟨γ, hi, he⟩ := L.exists_isometric_param
  rw [← he] at hz hw
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hw
  refine ⟨γ ((a+b)/2), ?_⟩
  simp only [hi.dist_eq, Real.dist_eq]
  rw [show a - (a+b)/2 = (a-b)/2 by ring, show (a+b)/2-b = (a-b)/2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨rfl, rfl⟩


variable {M : Type*} [PseudoMetricSpace M]

theorem global_three (F : ℍ → M)
    (h : ∀ z w, radius (dist z w) < 1/3 → dist (F z) (F w) ≤ cost (dist z w)) (z w : ℍ) :
    dist (F z) (F w) ≤ 3 * dist z w := by
  by_cases hzw : z = w
  · simp [hzw]
  have hpos := dist_pos.mpr hzw
  rw [← div_le_iff₀ hpos]
  refine le_of_forall_gt_imp_ge_of_dense fun k hk => ?_
  obtain ⟨δ, hd, he⟩ := small_cost hk
  have haux (n : ℕ) (a b : ℍ) (hn : dist a b < 2^n * δ) :
      dist (F a) (F b) ≤ k * dist a b := by
    induction n generalizing a b with
    | zero =>
      rw [pow_zero, one_mul] at hn
      obtain ⟨h1, h2⟩ := he _ dist_nonneg hn
      exact (h a b h1).trans h2
    | succ n ih =>
      obtain ⟨m, hm, hm'⟩ := midpoint a b
      rw [pow_succ] at hn
      have h1 := ih a m (by rw [hm]; linarith)
      have h2 := ih m b (by rw [hm']; linarith)
      rw [hm] at h1
      rw [hm'] at h2
      linarith [dist_triangle (F a) (F m) (F b)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist z w / δ) (by norm_num : (1 : ℝ) < 2)
  exact (div_le_iff₀ hpos).mpr (haux n z w ((div_lt_iff₀ hd).mp hn))

local notation "Δ" => extendedUnitDisc

theorem disk_global_three (F : Δ → M)
    (h : ∀ a b : Δ,
      let d := discPathDist (discFiniteHomeomorph a) (discFiniteHomeomorph b)
      radius d < 1/3 → dist (F a) (F b) ≤ cost d)
    (a b : Δ) :
    dist (F a) (F b) ≤ 3 * discPathDist (discFiniteHomeomorph a) (discFiniteHomeomorph b) := by
  let T := discFiniteHomeomorph.trans cayleyHomeomorph.symm
  have he (x y : Δ) : discPathDist (discFiniteHomeomorph x) (discFiniteHomeomorph y) =
      dist (T x) (T y) := discPathDist_eq_halfPlane _ _
  have hh (z w : ℍ) := h (T.symm z) (T.symm w)
  simp only [he, Homeomorph.apply_symm_apply] at hh
  simpa only [he, Function.comp_apply, Homeomorph.symm_apply_apply] using
    global_three (F ∘ T.symm) hh (T a) (T b)

end LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore
