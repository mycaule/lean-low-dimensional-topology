/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SimpleCircleLiftIntersectionCount
public import Mathlib.Tactic.Group

/-! Intersection counting when a representative shares one lifted arc with a circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A deck transformation carrying one point of a full embedded-circle lift
back into that lift is a power of its full period deck transformation. -/
theorem simpleCircleLift_deck_eq_zpow
    {G Y X : Type*} [Group G] [MulAction G Y] [TopologicalSpace X]
    (p : Y → X) (hp : ∀ (D : G) y, p (D • y) = p y)
    (hfree : ∀ (D : G) (y : Y), D • y = y → D = 1)
    (c : C(Circle, X)) (hc : Function.Injective c) (a : G) (F : ℝ → Y)
    (hproj : ∀ t, p (F t) = c (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t, F (t + 1) = a • F t)
    {D : G} {u : Y} (hu : u ∈ range F) (hDu : D • u ∈ range F) :
    ∃ n : ℤ, D = a ^ n := by
  obtain ⟨s, hs⟩ := hDu
  obtain ⟨t, ht⟩ := hu
  have hst : p (F s) = p (F t) := by rw [hs, ht, hp]
  obtain ⟨n, hn⟩ := simpleCircleLift_eq_zpow_of_projection_eq p c hc a F hproj hper s t hst
  have hact : D • u = a ^ n • u := by rw [← hs, ← ht, hn]
  refine ⟨n, ?_⟩
  have he : ((a ^ n)⁻¹ * D) • u = u := by rw [mul_smul, hact, inv_smul_smul]
  exact (inv_mul_eq_one.mp (hfree _ _ he)).symm

/-- All intersections on a shared lift consume one label. The remaining
labels are the actual projected intersection points on the other arc.
No perturbation of either circle is involved. -/
theorem projected_intersection_encard_le_shared_lift
    {G Y X : Type*} [Group G] [MulAction G Y] [TopologicalSpace X]
    (p : Y → X)
    (hp : ∀ (D : G) y, p (D • y) = p y)
    (hfiber : ∀ u v, p u = p v → ∃ D : G, D • u = v)
    (hfree : ∀ (D : G) (y : Y), D • y = y → D = 1)
    (a b J : G) (L N : Set Y)
    (hL : ∀ n : ℤ, ∀ z ∈ L, a ^ n • z ∈ L)
    (hN : ∀ n : ℤ, ∀ z ∈ N, b ^ n • z ∈ N)
    (hunique : ∀ D : G, (L ∩ (D • ·) '' N).Subsingleton)
    (c d : C(Circle, X)) (hc : Function.Injective c) (hd : Function.Injective d)
    (F H : ℝ → Y)
    (hFrange : range F = L)
    (hFproj : ∀ t, p (F t) = c (Circle.exp (2 * Real.pi * t)))
    (hHproj : ∀ t, p (H t) = d (Circle.exp (2 * Real.pi * t)))
    (hFper : ∀ t, F (t + 1) = a • F t)
    (hHper : ∀ t, H (t + 1) = b • H t)
    (hforce : ∀ D : G, (L ∩ (D • ·) '' N).Nonempty → ∃ s t : ℝ, F s = D • H t)
    (S : Set X)
    (hpieces : ∀ t ∈ Icc (0 : ℝ) 1, p (H t) ∈ p '' L →
      H t ∈ (J • ·) '' L ∨ p (H t) ∈ S) :
    (p '' L ∩ p '' N).encard ≤ S.encard + 1 := by
  classical
  let I : Set X := p '' L ∩ p '' N
  have hchoice (x : I) : ∃ z ∈ L, ∃ D : G, ∃ w ∈ N,
      p z = x.val ∧ D • w = z ∧ ∃ s t : ℝ, t ∈ Icc 0 1 ∧ F s = D • H t := by
    obtain ⟨z, hz, hpz⟩ := x.property.1
    obtain ⟨w, hw, hpw⟩ := x.property.2
    obtain ⟨D, hD⟩ := hfiber w z (hpw.trans hpz.symm)
    obtain ⟨s, t, hst⟩ := hforce D ⟨z, hz, w, hw, hD⟩
    let n : ℤ := ⌊t⌋
    let u : ℝ := t - n
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      dsimp only [u, n]
      exact ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have hHu : H t = b ^ n • H u := by
      rw [circleLift_integer_equivariance b H hHper]
      congr 1
      dsimp only [u]
      ring
    refine ⟨z, hz, D * b ^ n, b ^ (-n) • w, hN _ _ hw, hpz, ?_, s, u, hu, ?_⟩
    · rw [mul_smul, ← mul_smul (b ^ n) (b ^ (-n)), ← zpow_add, add_neg_cancel, zpow_zero, one_smul, hD]
    · rw [mul_smul, ← hHu]
      exact hst
  choose z hz D w hw hpz hDw s t ht hst using hchoice
  have hproj (x : I) : p (H (t x)) ∈ p '' L := by
    refine ⟨F (s x), hFrange ▸ mem_range_self _, ?_⟩
    rw [hst x, hp]
  have hclass (x : I) : H (t x) ∈ (J • ·) '' L ∨ p (H (t x)) ∈ S :=
    hpieces _ (ht x) (hproj x)
  let label : I → S ⊕ Unit := fun x =>
    if h : H (t x) ∈ (J • ·) '' L then Sum.inr () else Sum.inl ⟨p (H (t x)), (hclass x).resolve_left h⟩
  have same_double_coset (x y : I) (n m : ℤ)
      (he : D y * b ^ m = a ^ n * D x) : x = y := by
    have hmem : a ^ n • z x ∈ L ∩ (D y • ·) '' N := by
      refine ⟨hL n _ (hz x), b ^ m • w x, hN m _ (hw x), ?_⟩
      dsimp only
      rw [← mul_smul, he, mul_smul, hDw x]
    have heq := hunique (D y) ⟨hz y, w y, hw y, hDw y⟩ hmem
    apply Subtype.ext
    exact (hpz x).symm.trans ((hp (a ^ n) (z x)).symm.trans
      ((congrArg p heq).symm.trans (hpz y)))
  have shared_label (x : I) (hx : H (t x) ∈ (J • ·) '' L) :
      ∃ n : ℤ, D x * J = a ^ n := by
    obtain ⟨u, hu, hJu⟩ := hx
    change J • u = H (t x) at hJu
    apply simpleCircleLift_deck_eq_zpow p hp hfree c hc a F hFproj hFper
      (hFrange.symm ▸ hu)
    rw [mul_smul, hJu, ← hst x]
    exact mem_range_self _
  have hinj : Function.Injective label := by
    intro x y hxy
    by_cases hx : H (t x) ∈ (J • ·) '' L
    · by_cases hy : H (t y) ∈ (J • ·) '' L
      · obtain ⟨nx, hnx⟩ := shared_label x hx
        obtain ⟨ny, hny⟩ := shared_label y hy
        apply same_double_coset x y (ny - nx) 0
        have hxD : D x = a ^ nx * J⁻¹ := by rw [← hnx]; group
        have hyD : D y = a ^ ny * J⁻¹ := by rw [← hny]; group
        rw [zpow_zero, mul_one, hxD, hyD, zpow_sub]
        group
      · simp only [label, dite_eq_left hx, dite_eq_right hy] at hxy
        cases hxy
    · by_cases hy : H (t y) ∈ (J • ·) '' L
      · simp only [label, dite_eq_right hx, dite_eq_left hy] at hxy
        cases hxy
      · have hHxy : p (H (t y)) = p (H (t x)) := by
          simp only [label, dite_eq_right hx, dite_eq_right hy, Sum.inl.injEq] at hxy
          exact (congrArg Subtype.val hxy).symm
        have hFxy : p (F (s y)) = p (F (s x)) := by rw [hst y, hst x, hp, hp]; exact hHxy
        obtain ⟨n, hn⟩ := simpleCircleLift_eq_zpow_of_projection_eq
          p c hc a F hFproj hFper (s y) (s x) hFxy
        obtain ⟨m, hm⟩ := simpleCircleLift_eq_zpow_of_projection_eq
          p d hd b H hHproj hHper (t y) (t x) hHxy
        have hact : (D y * b ^ m) • H (t x) = (a ^ n * D x) • H (t x) := by
          rw [mul_smul, mul_smul, ← hm, ← hst y, ← hst x, hn]
        have he : D y * b ^ m = a ^ n * D x := by
          have hfree' : ((a ^ n * D x)⁻¹ * (D y * b ^ m)) • H (t x) = H (t x) := by
            rw [mul_smul, hact, inv_smul_smul]
          exact (inv_mul_eq_one.mp (hfree _ _ hfree')).symm
        exact same_double_coset x y n m he
  calc
    (p '' L ∩ p '' N).encard ≤ ENat.card (S ⊕ Unit) := ENat.card_le_card_of_injective hinj
    _ = S.encard + 1 := by simp

end LowDimensionalTopology.Geometry.Surfaces
