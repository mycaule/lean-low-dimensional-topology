module

public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionNumber
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
Intersection counting through full lifts of actual embedded circles.
The argument retains every original intersection point: two selected lifted
intersections with the same projection determine the same cyclic double coset.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

theorem circleLift_integer_equivariance {G Y : Type*} [Group G] [MulAction G Y]
    (a : G) (F : ℝ → Y) (hper : ∀ t, F (t + 1) = a • F t) (n : ℤ) (t : ℝ) :
    a ^ n • F t = F (t + (n : ℝ)) := by
  have hstep (s : ℝ) : a • F s = F (s + 1) := (hper s).symm
  have hinv (s : ℝ) : a⁻¹ • F s = F (s - 1) := by
    rw [inv_smul_eq_iff, hstep, sub_add_cancel]
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_smul, hstep, ih]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    congr 1
    push_cast
    ring

/-- Equal projections along the full lift of an embedded circle differ by
an integer power of its supplied full deck element. -/
theorem simpleCircleLift_eq_zpow_of_projection_eq
    {G Y X : Type*} [Group G] [MulAction G Y] [TopologicalSpace X]
    (p : Y → X) (c : C(Circle, X)) (hc : Function.Injective c)
    (a : G) (F : ℝ → Y)
    (hproj : ∀ t, p (F t) = c (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t, F (t + 1) = a • F t)
    (s t : ℝ) (hst : p (F s) = p (F t)) :
    ∃ n : ℤ, F s = a ^ n • F t := by
  have he := hc ((hproj s).symm.trans (hst.trans (hproj t)))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp he
  have hst' : s = t + n := by
    apply mul_left_cancel₀ (ne_of_gt Real.two_pi_pos)
    nlinarith only [hn]
  exact ⟨n, by rw [circleLift_integer_equivariance a F hper, hst']⟩

/-- In a free covering action, transverse lifted sets with unique pairwise
intersections inject their projected intersection into every pair of actual
embedded-circle lifts forced to cross the same translates. Infinite target
intersections are counted by `encard`, without a finiteness restriction. -/
theorem projected_intersection_encard_le_of_simple_circle_lifts
    {G Y X : Type*} [Group G] [MulAction G Y] [TopologicalSpace X]
    (p : Y → X)
    (hp : ∀ (a : G) y, p (a • y) = p y)
    (hfiber : ∀ u v, p u = p v → ∃ a : G, a • u = v)
    (hfree : ∀ (a : G) (y : Y), a • y = y → a = 1)
    (a b : G) (L N : Set Y)
    (hL : ∀ n : ℤ, ∀ z ∈ L, a ^ n • z ∈ L)
    (hN : ∀ n : ℤ, ∀ z ∈ N, b ^ n • z ∈ N)
    (hunique : ∀ D : G, (L ∩ (D • ·) '' N).Subsingleton)
    (c d : C(Circle, X)) (hc : Function.Injective c) (hd : Function.Injective d)
    (F H : ℝ → Y)
    (hFproj : ∀ t, p (F t) = c (Circle.exp (2 * Real.pi * t)))
    (hHproj : ∀ t, p (H t) = d (Circle.exp (2 * Real.pi * t)))
    (hFper : ∀ t, F (t + 1) = a • F t)
    (hHper : ∀ t, H (t + 1) = b • H t)
    (hforce : ∀ D : G, (L ∩ (D • ·) '' N).Nonempty →
      ∃ s t : ℝ, F s = D • H t) :
    (p '' L ∩ p '' N).encard ≤ (range c ∩ range d).encard := by
  classical
  let I : Set X := p '' L ∩ p '' N
  have hchoice (x : I) : ∃ z ∈ L, ∃ D : G, ∃ w ∈ N,
      p z = x.val ∧ D • w = z ∧ ∃ s t : ℝ, F s = D • H t := by
    obtain ⟨z, hz, hpz⟩ := x.property.1
    obtain ⟨w, hw, hpw⟩ := x.property.2
    obtain ⟨D, hD⟩ := hfiber w z (hpw.trans hpz.symm)
    obtain ⟨s, t, hst⟩ := hforce D ⟨z, hz, w, hw, hD⟩
    exact ⟨z, hz, D, w, hw, hpz, hD, s, t, hst⟩
  choose z hz D w hw hpz hDw s t hst using hchoice
  let f : I → ↥(range c ∩ range d : Set X) := fun x =>
    ⟨p (F (s x)), ⟨Circle.exp (2 * Real.pi * s x), (hFproj _).symm⟩,
      Circle.exp (2 * Real.pi * t x), by rw [hst x, hp, hHproj]⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hprojF : p (F (s y)) = p (F (s x)) :=
      (congrArg Subtype.val hxy).symm
    have hprojH : p (H (t y)) = p (H (t x)) := by
      calc
        p (H (t y)) = p (F (s y)) := by rw [hst y, hp]
        _ = p (F (s x)) := hprojF
        _ = p (H (t x)) := by rw [hst x, hp]
    obtain ⟨n, hn⟩ := simpleCircleLift_eq_zpow_of_projection_eq
      p c hc a F hFproj hFper (s y) (s x) hprojF
    obtain ⟨m, hm⟩ := simpleCircleLift_eq_zpow_of_projection_eq
      p d hd b H hHproj hHper (t y) (t x) hprojH
    have hact : (D y * b ^ m) • H (t x) = (a ^ n * D x) • H (t x) := by
      rw [mul_smul, mul_smul, ← hm, ← hst y, ← hst x, hn]
    have hgroup : D y * b ^ m = a ^ n * D x := by
      have he : ((a ^ n * D x)⁻¹ * (D y * b ^ m)) • H (t x) = H (t x) := by
        rw [mul_smul, hact, inv_smul_smul]
      exact (inv_mul_eq_one.mp (hfree _ _ he)).symm
    have hmem : a ^ n • z x ∈ L ∩ (D y • ·) '' N := by
      refine ⟨hL n _ (hz x), b ^ m • w x, hN m _ (hw x), ?_⟩
      change D y • (b ^ m • w x) = a ^ n • z x
      rw [← mul_smul, hgroup, mul_smul, hDw x]
    have heq := hunique (D y) ⟨hz y, w y, hw y, hDw y⟩ hmem
    apply Subtype.ext
    exact (hpz x).symm.trans ((hp (a ^ n) (z x)).symm.trans
      ((congrArg p heq).symm.trans (hpz y)))
  exact Function.Embedding.encard_le ⟨f, hinj⟩

end LowDimensionalTopology.Geometry.Surfaces
