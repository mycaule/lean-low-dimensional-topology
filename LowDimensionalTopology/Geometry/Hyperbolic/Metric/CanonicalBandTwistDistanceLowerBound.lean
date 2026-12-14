module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CanonicalBandProjectionWidth

/-! The actual normalized canonical-band avoidance hypothesis suffices for
the signed four-point axial twist estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

set_option backward.isDefEq.respectTransparency false in
theorem signed_axis_twist_distance_lower_bound_of_canonicalBand_avoidance
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (B C : HalfPlaneLine)
    (hB : (HalfPlaneLine.vertical 0).HDisjoint
      (B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)))
    (hC : (HalfPlaneLine.vertical 0).HDisjoint
      (C.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)))
    (s : ℝ) (hs : 0 < s)
    (havoidB : Disjoint (B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)).carrier
      (hCanonicalRegion (hLogDilationSL s)))
    (havoidC : Disjoint (C.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)).carrier
      (hCanonicalRegion (hLogDilationSL s)))
    (b₀ b₁ c₀ c₁ : ℍ) (hb₀ : b₀ ∈ B.carrier) (hb₁ : b₁ ∈ B.carrier)
    (hc₀ : c₀ ∈ C.carrier) (hc₁ : c₁ ∈ C.carrier)
    (v t : ℝ) (hv : v = 1 / 2 ∨ v = -(1 / 2)) :
    |t| ≤ 2 * (2 * s) + dist b₀ c₀ +
      dist b₁ ((A * hLogDilationSL (v * t) * A⁻¹) • c₁) := by
  let S := A⁻¹
  let B' := B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)
  let C' := C.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)
  have hcar (L : HalfPlaneLine) :
      (L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)).carrier = (S • · : ℍ → ℍ) '' L.carrier :=
    L.realGLMap_carrier _
  have he : 2 * s / 2 = s := by ring
  have hBB : Disjoint B'.carrier
      ((hLogDilationSL (2 * s / 2) • · : ℍ → ℍ) '' B'.carrier) := by
    rw [he]
    exact B'.disjoint_logDilation_image_of_canonicalBand_avoidance hB s hs havoidB
  have hCC : Disjoint C'.carrier
      ((hLogDilationSL (2 * s / 2) • · : ℍ → ℍ) '' C'.carrier) := by
    rw [he]
    exact C'.disjoint_logDilation_image_of_canonicalBand_avoidance hC s hs havoidC
  have hbound := vertical_axis_twist_distance_lower_bound B' C' hB hC (2 * s) (by positivity)
    hBB hCC (S • b₀) (S • b₁) (S • c₀) (S • c₁)
    (hcar B ▸ mem_image_of_mem _ hb₀) (hcar B ▸ mem_image_of_mem _ hb₁)
    (hcar C ▸ mem_image_of_mem _ hc₀) (hcar C ▸ mem_image_of_mem _ hc₁) (2 * v * t)
  have hp : 2 * v * t / 2 = v * t := by ring
  have ha : |2 * v * t| = |t| := by rcases hv with rfl | rfl <;> simp
  rw [hp, ha] at hbound
  have hd₀ : dist (S • b₀) (S • c₀) = dist b₀ c₀ := (hSLIsometry S).isometry.dist_eq _ _
  have hd₁ : dist (S • b₁) (hLogDilationSL (v * t) • (S • c₁)) =
      dist b₁ ((A * hLogDilationSL (v * t) * A⁻¹) • c₁) := by
    have he : hLogDilationSL (v * t) • (S • c₁) =
        S • ((A * hLogDilationSL (v * t) * A⁻¹) • c₁) := by
      simp only [S, mul_smul, inv_smul_smul]
    rw [he]
    exact (hSLIsometry S).isometry.dist_eq _ _
  rwa [hd₀, hd₁] at hbound

end LowDimensionalTopology.Geometry.Hyperbolic
