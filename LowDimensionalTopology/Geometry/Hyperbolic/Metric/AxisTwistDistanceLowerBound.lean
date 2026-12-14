module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.TranslatedLineProjectionWidth

/-! Two disjoint lifted cuffs constrain a real axial twist through four
actual points. The bound is independent of the number of crossings of the
original curves. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

theorem HalfPlaneLine.verticalAxisProjectionCoordinate_diameter_le_of_logDilation
    (B : HalfPlaneLine) (hB : (HalfPlaneLine.vertical 0).HDisjoint B)
    (ell : ℝ) (hell : 0 < ell)
    (hdis : Disjoint B.carrier ((hLogDilationSL (ell / 2) • · : ℍ → ℍ) '' B.carrier))
    (z w : ℍ) (hz : z ∈ B.carrier) (hw : w ∈ B.carrier) :
    dist (verticalAxisProjectionCoordinate z) (verticalAxisProjectionCoordinate w) ≤ ell := by
  have he : (hLogDilationSL (ell / 2) • · : ℍ → ℍ) =
      (verticalDilationSL (Real.exp ell) (Real.exp_pos _) • · : ℍ → ℍ) := by
    funext u
    rw [logDilation_smul_eq_verticalDilation]
    have he : 2 * (ell / 2) = ell := by ring
    simp only [he]
  apply B.verticalAxisProjectionCoordinate_diameter_le hB ell hell
    (he ▸ hdis) z w hz hw

theorem vertical_axis_twist_distance_lower_bound
    (B C : HalfPlaneLine)
    (hB : (HalfPlaneLine.vertical 0).HDisjoint B)
    (hC : (HalfPlaneLine.vertical 0).HDisjoint C)
    (ell : ℝ) (hell : 0 < ell)
    (hBB : Disjoint B.carrier ((hLogDilationSL (ell / 2) • · : ℍ → ℍ) '' B.carrier))
    (hCC : Disjoint C.carrier ((hLogDilationSL (ell / 2) • · : ℍ → ℍ) '' C.carrier))
    (b₀ b₁ c₀ c₁ : ℍ) (hb₀ : b₀ ∈ B.carrier) (hb₁ : b₁ ∈ B.carrier)
    (hc₀ : c₀ ∈ C.carrier) (hc₁ : c₁ ∈ C.carrier) (t : ℝ) :
    |t| ≤ 2 * ell + dist b₀ c₀ + dist b₁ (hLogDilationSL (t / 2) • c₁) := by
  have hwidthB := B.verticalAxisProjectionCoordinate_diameter_le_of_logDilation
    hB ell hell hBB b₀ b₁ hb₀ hb₁
  have hwidthC := C.verticalAxisProjectionCoordinate_diameter_le_of_logDilation
    hC ell hell hCC c₀ c₁ hc₀ hc₁
  have hold := verticalAxisProjectionCoordinate_dist_le b₀ c₀
  have hnew := verticalAxisProjectionCoordinate_dist_le b₁ (hLogDilationSL (t / 2) • c₁)
  rw [verticalAxisProjectionCoordinate_logDilation] at hnew
  rw [Real.dist_eq, abs_le] at hwidthB hwidthC hold hnew
  rw [abs_le]
  constructor <;> linarith [hwidthB.1, hwidthB.2, hwidthC.1, hwidthC.2,
    hold.1, hold.2, hnew.1, hnew.2]

set_option backward.isDefEq.respectTransparency false in
theorem axis_twist_distance_lower_bound
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (B C : HalfPlaneLine)
    (hB : (HalfPlaneLine.vertical 0).HDisjoint
      (B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)))
    (hC : (HalfPlaneLine.vertical 0).HDisjoint
      (C.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)))
    (ell : ℝ) (hell : 0 < ell)
    (hBB : Disjoint B.carrier (((A * hLogDilationSL (ell / 2) * A⁻¹) • · : ℍ → ℍ) '' B.carrier))
    (hCC : Disjoint C.carrier (((A * hLogDilationSL (ell / 2) * A⁻¹) • · : ℍ → ℍ) '' C.carrier))
    (b₀ b₁ c₀ c₁ : ℍ) (hb₀ : b₀ ∈ B.carrier) (hb₁ : b₁ ∈ B.carrier)
    (hc₀ : c₀ ∈ C.carrier) (hc₁ : c₁ ∈ C.carrier) (t : ℝ) :
    |t| ≤ 2 * ell + dist b₀ c₀ + dist b₁ ((A * hLogDilationSL (t / 2) * A⁻¹) • c₁) := by
  let S := A⁻¹
  let B' := B.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)
  let C' := C.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)
  have hcar (L : HalfPlaneLine) :
      (L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)).carrier = (S • · : ℍ → ℍ) '' L.carrier :=
    L.realGLMap_carrier _
  have htranslate (L : HalfPlaneLine)
      (hdis : Disjoint L.carrier
        (((A * hLogDilationSL (ell / 2) * A⁻¹) • · : ℍ → ℍ) '' L.carrier)) :
      Disjoint (L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)).carrier
        ((hLogDilationSL (ell / 2) • · : ℍ → ℍ) ''
          (L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)).carrier) := by
    have h := Set.disjoint_image_of_injective (hSLIsometry S).isometry.injective hdis
    change Disjoint ((S • · : ℍ → ℍ) '' L.carrier)
      ((S • · : ℍ → ℍ) ''
        (((A * hLogDilationSL (ell / 2) * A⁻¹) • · : ℍ → ℍ) '' L.carrier)) at h
    have he : (S • · : ℍ → ℍ) ''
        (((A * hLogDilationSL (ell / 2) * A⁻¹) • · : ℍ → ℍ) '' L.carrier) =
        (hLogDilationSL (ell / 2) • · : ℍ → ℍ) '' ((S • · : ℍ → ℍ) '' L.carrier) := by
      simp only [image_image]
      congr 1
      funext z
      simp only [S, mul_smul, inv_smul_smul]
    rw [he, ← hcar] at h
    exact h
  have hbound := vertical_axis_twist_distance_lower_bound B' C' hB hC ell hell
    (htranslate B hBB) (htranslate C hCC) (S • b₀) (S • b₁) (S • c₀) (S • c₁)
    (hcar B ▸ mem_image_of_mem _ hb₀) (hcar B ▸ mem_image_of_mem _ hb₁)
    (hcar C ▸ mem_image_of_mem _ hc₀) (hcar C ▸ mem_image_of_mem _ hc₁) t
  have hd₀ : dist (S • b₀) (S • c₀) = dist b₀ c₀ := (hSLIsometry S).isometry.dist_eq _ _
  have hd₁ : dist (S • b₁) (hLogDilationSL (t / 2) • (S • c₁)) =
      dist b₁ ((A * hLogDilationSL (t / 2) * A⁻¹) • c₁) := by
    have he : hLogDilationSL (t / 2) • (S • c₁) =
        S • ((A * hLogDilationSL (t / 2) * A⁻¹) • c₁) := by
      simp only [S, mul_smul, inv_smul_smul]
    rw [he]
    exact (hSLIsometry S).isometry.dist_eq _ _
  rwa [hd₀, hd₁] at hbound

end LowDimensionalTopology.Geometry.Hyperbolic
