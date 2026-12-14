/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.TwistCrossingSegmentComposition
public import Mathlib.Data.Set.Card

/-! Finite real crossing sets propagate the adjacent geometric estimates
to every actual cut segment. The induction measures the number of strict
intermediate crossings; every splitting point is constructed geometrically.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Induct over the finite strict interval of intermediate real crossings. -/
theorem finite_real_crossing_interval_induction
    (E : Set ℝ) (hE : E.Finite) (P : ℝ → ℝ → Prop)
    (hadj : ∀ x ∈ E, ∀ y ∈ E, x < y → E ∩ Ioo x y = ∅ → P x y)
    (hstep : ∀ x ∈ E, ∀ c ∈ E, ∀ y ∈ E, x < c → c < y →
      P x c → P c y → P x y) :
    ∀ x ∈ E, ∀ y ∈ E, x < y → P x y := by
  suffices hh : ∀ n : ℕ, ∀ x ∈ E, ∀ y ∈ E, x < y →
      (E ∩ Ioo x y).ncard = n → P x y by
    intro x hx y hy hxy
    exact hh _ x hx y hy hxy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx y hy hxy hn
    by_cases hempty : E ∩ Ioo x y = ∅
    · exact hadj x hx y hy hxy hempty
    obtain ⟨c, hc, hxc, hcy⟩ : ∃ c ∈ E, x < c ∧ c < y := by
      obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      exact ⟨c, hc.1, hc.2⟩
    have hleft : E ∩ Ioo x c ⊂ E ∩ Ioo x y := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        exact ⟨hz.1, hz.2.1, hz.2.2.trans hcy⟩
      · intro heq
        have hc' : c ∈ E ∩ Ioo x c := heq.symm ▸ ⟨hc, hxc, hcy⟩
        exact (lt_irrefl c) hc'.2.2
    have hright : E ∩ Ioo c y ⊂ E ∩ Ioo x y := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        exact ⟨hz.1, hxc.trans hz.2.1, hz.2.2⟩
      · intro heq
        have hc' : c ∈ E ∩ Ioo c y := heq.symm ▸ ⟨hc, hxc, hcy⟩
        exact (lt_irrefl c) hc'.2.1
    have hleftn : (E ∩ Ioo x c).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard hleft (hE.inter_of_left _)
    have hrightn : (E ∩ Ioo c y).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard hright (hE.inter_of_left _)
    exact hstep x hx c hc y hy hxc hcy
      (ih _ hleftn x hx c hc hxc rfl) (ih _ hrightn c hc y hy hcy rfl)

/-- An actual intermediate crossing gives an exact split at every time
and for every pair of endpoint parameters. -/
theorem twistCrossingSegmentDistance_exists_split
    (E : Set ℝ) {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (α : ℝ → ℝ → ℍ) (hα : ∀ x ∈ E, IsHGeodesicParam (α x))
    (hdisj : E.Pairwise fun x y => Disjoint (range (α x)) (range (α y)))
    (hcross : ∀ x ∈ E, γ x ∈ range (α x))
    (F : ℝ → ℍ ≃ₜ ℍ) {x c y : ℝ} (hx : x ∈ E) (hc : c ∈ E) (hy : y ∈ E)
    (hxc : x < c) (hcy : c < y) :
    ∀ t u v : ℝ, ∃ w : ℝ,
      twistCrossingSegmentDistance F α x c t u w +
        twistCrossingSegmentDistance F α c y t w v = twistCrossingSegmentDistance F α x y t u v := by
  intro t u v
  exact exists_moving_crossing_point_distance_add hγ (hα x hx).1.continuous
    (hα y hy).1.continuous (hα c hc) (hdisj hx hc hxc.ne)
    (hdisj hy hc hcy.ne.symm) hxc hcy (hcross x hx) (hcross c hc) (hcross y hy) (F t) u v

/-- Adjacent midpoint estimates and their actual equality restrictions
hold for every pair of crossings in the same finite ordered family. -/
theorem twistCrossingSegmentMidpointControl_of_adjacent
    (E : Set ℝ) (hE : E.Finite) {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (α : ℝ → ℝ → ℍ) (hα : ∀ x ∈ E, IsHGeodesicParam (α x))
    (hdisj : E.Pairwise fun x y => Disjoint (range (α x)) (range (α y)))
    (hcross : ∀ x ∈ E, γ x ∈ range (α x))
    (F : ℝ → ℍ ≃ₜ ℍ) (σ : ℝ → ℝ)
    (hadj : TwistAdjacentSegmentMidpointControl E F α σ) :
    ∀ x ∈ E, ∀ y ∈ E, x < y → TwistCrossingSegmentMidpointControl F α σ x y := by
  apply finite_real_crossing_interval_induction E hE _ hadj
  intro x hx c hc y hy hxc hcy hleft hright
  exact twistCrossingSegmentMidpointControl_of_split F α σ x c y
    (twistCrossingSegmentDistance_exists_split E hγ α hα hdisj hcross F hx hc hy hxc hcy)
    hleft hright

/-- Adjacent uniform sublevel bounds control the actual two endpoint
parameters for every cut segment in the finite ordered crossing family. -/
theorem twistCrossingSegmentEndpointBounds_of_adjacent
    (E : Set ℝ) (hE : E.Finite) {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (α : ℝ → ℝ → ℍ) (hα : ∀ x ∈ E, IsHGeodesicParam (α x))
    (hdisj : E.Pairwise fun x y => Disjoint (range (α x)) (range (α y)))
    (hcross : ∀ x ∈ E, γ x ∈ range (α x))
    (F : ℝ → ℍ ≃ₜ ℍ) (σ : ℝ → ℝ)
    (hadj : TwistAdjacentSegmentEndpointBounds E F α σ) :
    ∀ x ∈ E, ∀ y ∈ E, x < y → TwistCrossingSegmentEndpointBounds F α σ x y := by
  apply finite_real_crossing_interval_induction E hE _ hadj
  intro x hx c hc y hy hxc hcy hleft hright
  exact twistCrossingSegmentEndpointBounds_of_split F α σ x c y
    (twistCrossingSegmentDistance_exists_split E hγ α hα hdisj hcross F hx hc hy hxc hcy)
    hleft hright

/-- A nonzero intermediate signed twist makes the full midpoint
estimate strict at distinct times, with arbitrary endpoint parameters. -/
theorem twistCrossingSegment_strict_midpoint_of_intermediate
    (E : Set ℝ) (hE : E.Finite) {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (α : ℝ → ℝ → ℍ) (hα : ∀ x ∈ E, IsHGeodesicParam (α x))
    (hdisj : E.Pairwise fun x y => Disjoint (range (α x)) (range (α y)))
    (hcross : ∀ x ∈ E, γ x ∈ range (α x))
    (F : ℝ → ℍ ≃ₜ ℍ) (σ : ℝ → ℝ)
    (hadj : TwistAdjacentSegmentMidpointControl E F α σ)
    {x c y : ℝ} (hx : x ∈ E) (hc : c ∈ E) (hy : y ∈ E)
    (hxc : x < c) (hcy : c < y) (hσc : σ c ≠ 0)
    (t r u₁ v₁ u₂ v₂ : ℝ) (htr : t ≠ r) :
    twistCrossingSegmentDistance F α x y ((t + r) / 2) ((u₁ + u₂) / 2) ((v₁ + v₂) / 2) <
      (twistCrossingSegmentDistance F α x y t u₁ v₁ +
        twistCrossingSegmentDistance F α x y r u₂ v₂) / 2 := by
  have hall := twistCrossingSegmentMidpointControl_of_adjacent E hE hγ α hα hdisj hcross F σ hadj
  exact twistCrossingSegment_strict_midpoint_of_split F α σ x c y
    (twistCrossingSegmentDistance_exists_split E hγ α hα hdisj hcross F hx hc hy hxc hcy)
    (hall x hx c hc hxc) (hall c hc y hy hcy) hσc t r u₁ v₁ u₂ v₂ htr

end LowDimensionalTopology.Geometry.Hyperbolic
