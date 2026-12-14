/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnDistanceBounds
public import Mathlib.Analysis.Convex.Function

/-! Convexity and exact positive homogeneity of the returning distance model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The profile is literally a maximum of four homogeneous linear expressions. -/
theorem pantsReturnProfileModel_eq_max_linear (a b c x : ℝ) :
    pantsReturnProfileModel a b c x =
      max (max (x + c - a) (x + b - 2 * a)) (max (-x + c - a) (-x + b)) := by
  unfold pantsReturnProfileModel pantsReturnWeightExponent
  simp only [← max_sub_sub_right, add_max]
  congr 1 <;> congr 1 <;> ring

theorem pantsReturnProfileModel_homogeneous (k : ℝ) (hk : 0 ≤ k) (a b c x : ℝ) :
    pantsReturnProfileModel (k * a) (k * b) (k * c) (k * x) =
      k * pantsReturnProfileModel a b c x := by
  rw [pantsReturnProfileModel_eq_max_linear, pantsReturnProfileModel_eq_max_linear,
    mul_max_of_nonneg _ _ hk, mul_max_of_nonneg _ _ hk, mul_max_of_nonneg _ _ hk]
  congr 1 <;> congr 1 <;> ring

/-- All five actual length/clock variables scale exactly, without an additive constant. -/
theorem pantsReturnDistanceModel_homogeneous (k : ℝ) (hk : 0 ≤ k) (a b c x y : ℝ) :
    pantsReturnDistanceModel (k * a) (k * b) (k * c) (k * x) (k * y) =
      k * pantsReturnDistanceModel a b c x y := by
  unfold pantsReturnDistanceModel
  rw [pantsReturnProfileModel_homogeneous k hk, pantsReturnProfileModel_homogeneous k hk,
    show k * x - k * y = k * (x - y) by ring, abs_mul, abs_of_nonneg hk,
    ← mul_add, ← mul_max_of_nonneg _ _ hk]

private theorem convex_max {f g : (Fin 5 → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) :
    ConvexOn ℝ univ (fun v => max (f v) (g v)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hf' := hf.2 hx hy ha hb hab
  have hg' := hg.2 hx hy ha hb hab
  change max (f (a • x + b • y)) (g (a • x + b • y)) ≤
    a * max (f x) (g x) + b * max (f y) (g y)
  change f (a • x + b • y) ≤ a * f x + b * f y at hf'
  change g (a • x + b • y) ≤ a * g x + b * g y at hg'
  apply max_le
  · exact hf'.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  · exact hg'.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

private theorem return_profile_convex (i : Fin 5) :
    ConvexOn ℝ univ (fun v : Fin 5 → ℝ => pantsReturnProfileModel (v 0) (v 1) (v 2) (v i)) := by
  let p : Fin 5 → (Fin 5 → ℝ) →ₗ[ℝ] ℝ := fun j => LinearMap.proj j
  have h₁ := (p i + p 2 - p 0).convexOn (convex_univ : Convex ℝ (univ : Set (Fin 5 → ℝ)))
  have h₂ := (p i + p 1 - (2 : ℝ) • p 0).convexOn (convex_univ : Convex ℝ (univ : Set (Fin 5 → ℝ)))
  have h₃ := (-p i + p 2 - p 0).convexOn (convex_univ : Convex ℝ (univ : Set (Fin 5 → ℝ)))
  have h₄ := (-p i + p 1).convexOn (convex_univ : Convex ℝ (univ : Set (Fin 5 → ℝ)))
  simpa only [pantsReturnProfileModel_eq_max_linear, p, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.proj_apply, smul_eq_mul] using
    convex_max (convex_max h₁ h₂) (convex_max h₃ h₄)

/-- The actual return model is convex jointly in the three half cuff lengths
and both signed seam-foot clocks. -/
theorem pantsReturnDistanceModel_convex :
    ConvexOn ℝ univ (fun v : Fin 5 → ℝ => pantsReturnDistanceModel (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  let p : Fin 5 → (Fin 5 → ℝ) →ₗ[ℝ] ℝ := fun j => LinearMap.proj j
  have h₁ := (p 3 - p 4).convexOn (convex_univ : Convex ℝ (univ : Set (Fin 5 → ℝ)))
  have h₂ := (p 4 - p 3).convexOn (convex_univ : Convex ℝ (univ : Set (Fin 5 → ℝ)))
  have hbase : ConvexOn ℝ univ (fun v : Fin 5 → ℝ => |v 3 - v 4|) := by
    simpa only [abs_eq_max_neg, p, LinearMap.sub_apply, LinearMap.proj_apply, neg_sub] using convex_max h₁ h₂
  exact convex_max hbase ((return_profile_convex 3).add (return_profile_convex 4))

end LowDimensionalTopology.Geometry.Hyperbolic
