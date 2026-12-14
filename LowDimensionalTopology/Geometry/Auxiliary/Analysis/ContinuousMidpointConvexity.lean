/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Continuous strict midpoint convexity on the real line

The closed-epigraph argument below adapts `closed_convex_of_midpoint` from
`google-deepmind/formal-papers`,
`PaperLib/Probability/SetValuedMartingale/Decomposable.lean` (read-only source).
That module cites Hiai--Umegaki, *Integrals, conditional expectations, and
martingales of multivalued functions* (1977), and Castaing--Valadier,
*Convex Analysis and Measurable Multifunctions* (1977). Only its elementary
dyadic closed-set lemma is used here, specialized to the real plane.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

private theorem closed_midpoint_convex_plane {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S) :
    Convex ℝ S := by
  have hdyadic : ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ x ∈ S, ∀ y ∈ S,
      ((k : ℝ) / (2 : ℝ) ^ n) • x + ((1 - (k : ℝ) / (2 : ℝ) ^ n)) • y ∈ S := by
    intro n
    induction n with
    | zero =>
      intro k hk x hx y hy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
      · simpa using hy
      · simpa using hx
    | succ n ih =>
      intro k hk x hx y hy
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      by_cases hle : k ≤ 2 ^ n
      · have h1 := ih k hle x hx y hy
        have hc1 : (k : ℝ) / (2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ((k : ℝ) / (2 : ℝ) ^ n) := by
          rw [pow_succ]; ring
        have h_id : ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y =
            (1 / 2 : ℝ) • (((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y) +
              (1 / 2 : ℝ) • y := by
          rw [hc1]; module
        rw [h_id]
        exact hmid _ h1 y hy
      · have hk' : k - 2 ^ n ≤ 2 ^ n := by omega
        have hk_cast : (k : ℝ) = (k - 2 ^ n : ℕ) + (2 : ℝ) ^ n := by
          have hge : 2 ^ n ≤ k := Nat.le_of_not_le hle
          exact_mod_cast (Nat.sub_add_cancel hge).symm
        have h1 := ih (k - 2 ^ n) hk' x hx y hy
        have hc1 : (k : ℝ) / (2 : ℝ) ^ (n + 1) =
            1 / 2 + (1 / 2 : ℝ) * ((k - 2 ^ n : ℕ) / (2 : ℝ) ^ n) := by
          rw [hk_cast, pow_succ]; field_simp [h2n_ne]; ring
        have h_id : ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y =
            (1 / 2 : ℝ) • x + (1 / 2 : ℝ) •
              (((k - 2 ^ n : ℕ) / (2 : ℝ) ^ n) • x +
                (1 - (k - 2 ^ n : ℕ) / (2 : ℝ) ^ n) • y) := by
          rw [hc1]; module
        rw [h_id]
        exact hmid x hx _ h1
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hden_pos : 0 < ‖x - y‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hden_pos) one_half_lt_one
  let k : ℕ := min (2 ^ n) ⌊a * (2 : ℝ) ^ n⌋₊
  have hk_le : k ≤ 2 ^ n := min_le_left _ _
  refine ⟨((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y,
    hdyadic n k hk_le x hx y hy, ?_⟩
  have hk_eq : k = ⌊a * (2 : ℝ) ^ n⌋₊ := by
    refine min_eq_right (Nat.floor_le_of_le ?_)
    have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    simpa [Nat.cast_pow] using mul_le_of_le_one_left h2n_nn ha1
  have habs_le : |a - (k : ℝ) / (2 : ℝ) ^ n| ≤ (1 / 2 : ℝ) ^ n := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 : (k : ℝ) ≤ a * (2 : ℝ) ^ n := by
      rw [hk_eq]; exact Nat.floor_le (by positivity)
    have hfl2 : a * (2 : ℝ) ^ n < (k : ℝ) + 1 := by
      rw [hk_eq]; exact Nat.lt_floor_add_one _
    rw [one_div, inv_pow, abs_le]
    constructor
    · have h_sub : -((2 : ℝ) ^ n)⁻¹ ≤ a - (k : ℝ) / (2 : ℝ) ^ n := by
        have h_div : (k : ℝ) / (2 : ℝ) ^ n ≤ a := (div_le_iff₀ h2n_pos).mpr hfl1
        have h_inv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
        linarith
      exact h_sub
    · have h_upper : a - (k : ℝ) / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n)⁻¹ := by
        have h_div : a ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := (le_div_iff₀ h2n_pos).mpr hfl2.le
        rw [add_div, one_div] at h_div
        linarith
      exact h_upper
  have hdiff : (a • x + (1 - a) • y) -
      (((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y) =
      (a - (k : ℝ) / (2 : ℝ) ^ n) • (x - y) := by module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
  calc
    |a - (k : ℝ) / (2 : ℝ) ^ n| * ‖x - y‖
      ≤ (1 / 2 : ℝ) ^ n * (‖x - y‖ + 1) := by
        nlinarith [norm_nonneg (x - y), abs_nonneg (a - (k : ℝ) / (2 : ℝ) ^ n)]
    _ < (ε / (‖x - y‖ + 1)) * (‖x - y‖ + 1) :=
        mul_lt_mul_of_pos_right hn hden_pos
    _ = ε := div_mul_cancel₀ ε hden_pos.ne'


/-- A continuous real function satisfying the non-strict midpoint inequality
is convex on the entire real line. -/
theorem convexOn_univ_of_continuous_midpoint (f : ℝ → ℝ) (hf : Continuous f)
    (hmid : ∀ s t : ℝ, f ((s + t) / 2) ≤ (f s + f t) / 2) :
    ConvexOn ℝ univ f := by
  apply convexOn_of_convex_epigraph
  apply closed_midpoint_convex_plane
  · exact isClosed_univ.inter (isClosed_le (hf.comp continuous_fst) continuous_snd)
  · intro x hx y hy
    refine ⟨mem_univ _, ?_⟩
    change f ((1 / 2) * x.1 + (1 / 2) * y.1) ≤
      (1 / 2) * x.2 + (1 / 2) * y.2
    have hm := hmid x.1 y.1
    have he : (1 / 2 : ℝ) * x.1 + (1 / 2) * y.1 = (x.1 + y.1) / 2 := by ring
    rw [he]
    linarith [hx.2, hy.2]

/-- A continuous real function with a strict midpoint inequality for every
distinct pair is strictly convex on the entire real line. -/
theorem strictConvexOn_univ_of_continuous_strict_midpoint (f : ℝ → ℝ)
    (hf : Continuous f)
    (hmid : ∀ s t : ℝ, s ≠ t → f ((s + t) / 2) < (f s + f t) / 2) :
    StrictConvexOn ℝ univ f := by
  have hconv : ConvexOn ℝ univ f :=
    convexOn_univ_of_continuous_midpoint f hf (fun s t => by
      by_cases hst : s = t
      · subst t
        have he : (s + s) / 2 = s := by ring
        rw [he]
        linarith
      · exact (hmid s t hst).le)
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ hst a b ha hb hab
  simp only [smul_eq_mul]
  have hm := hmid s t hst
  rcases le_total b a with hba | hab'
  · have hc := hconv.2 (mem_univ s) (mem_univ ((s + t) / 2))
      (sub_nonneg.mpr hba) (show 0 ≤ 2 * b by positivity)
      (show a - b + 2 * b = 1 by linarith)
    have he : (a - b) * s + (2 * b) * ((s + t) / 2) = a * s + b * t := by ring
    simp only [smul_eq_mul, he] at hc
    nlinarith
  · have hc := hconv.2 (mem_univ ((s + t) / 2)) (mem_univ t)
      (show 0 ≤ 2 * a by positivity) (sub_nonneg.mpr hab')
      (show 2 * a + (b - a) = 1 by linarith)
    have he : (2 * a) * ((s + t) / 2) + (b - a) * t = a * s + b * t := by ring
    simp only [smul_eq_mul, he] at hc
    nlinarith

/-- Attained finite-dimensional minima inherit strict midpoint convexity
when every pair of minimizing competitors has a strict midpoint competitor. -/
theorem finite_attained_min_strictConvexOn {n : ℕ}
    (cost : ℝ → (Fin n → ℝ) → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hmin : ∀ t : ℝ, ∃ x : Fin n → ℝ, cost t x = f t)
    (hbelow : ∀ (t : ℝ) (x : Fin n → ℝ), f t ≤ cost t x)
    (hmid : ∀ (s t : ℝ) (x y : Fin n → ℝ), s ≠ t →
      ∃ z : Fin n → ℝ, cost ((s + t) / 2) z < (cost s x + cost t y) / 2) :
    StrictConvexOn ℝ univ f := by
  apply strictConvexOn_univ_of_continuous_strict_midpoint f hf
  intro s t hst
  obtain ⟨x, hx⟩ := hmin s
  obtain ⟨y, hy⟩ := hmin t
  obtain ⟨z, hz⟩ := hmid s t x y hst
  rw [hx, hy] at hz
  exact (hbelow ((s + t) / 2) z).trans_lt hz

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
