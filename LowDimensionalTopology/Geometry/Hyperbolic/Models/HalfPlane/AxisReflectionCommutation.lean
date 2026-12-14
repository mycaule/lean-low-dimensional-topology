/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.GeodesicReflections

/-!
# Reflection commutes with a real isometry preserving two points of its line

Two distinct points determine the actual hyperbolic line. Their images lying
on the same line therefore force the whole image line to coincide with it.
The existing conjugacy theorem for genuine reflections gives commutation.
For the imaginary axis this identifies the two reflected chart transitions
used in the double of an original geodesic-boundary surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- If an actual real fractional-linear isometry sends two distinct points
of a given line back to that line, it commutes with its genuine reflection.
Both determinant signs are allowed. -/
theorem HalfPlaneLine.reflection_commute_of_two_images
    (L : HalfPlaneLine) (g : GL (Fin 2) ℝ) {a b : ℍ} (hab : a ≠ b)
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hga : g • a ∈ L.carrier) (hgb : g • b ∈ L.carrier) (z : ℍ) :
    g • L.reflection z = L.reflection (g • z) := by
  obtain ⟨M, hM, hact⟩ := L.reflection_conjugation_exists g
  have hgaM : g • a ∈ M.carrier := by
    rw [hM]
    exact mem_image_of_mem (g • ·) ha
  have hgbM : g • b ∈ M.carrier := by
    rw [hM]
    exact mem_image_of_mem (g • ·) hb
  have hML : M = L :=
    M.eq_of_two_points L ((MulAction.injective g).ne hab) hgaM hgbM hga hgb
  have he := hact (g • z)
  simpa only [inv_smul_smul, hML] using he

private theorem axis_reflection_eq_J (z : ℍ) :
    (HalfPlaneLine.vertical 0).reflection z = UpperHalfPlane.J • z := by
  apply UpperHalfPlane.ext
  change (verticalReflection 0 z : ℂ) = (UpperHalfPlane.J • z : ℍ)
  rw [verticalReflection_coe, UpperHalfPlane.coe_J_smul]
  simp

/-- Two distinct actual axis points whose images remain on the axis force
commutation with the native involution `J` on the entire hyperbolic plane. -/
theorem realGL_axisReflection_commute_of_two_axis_images
    (g : GL (Fin 2) ℝ) {a b : ℍ} (ha : a.re = 0) (hb : b.re = 0)
    (hab : a ≠ b) (hga : (g • a).re = 0) (hgb : (g • b).re = 0) (z : ℍ) :
    g • (UpperHalfPlane.J • z) = UpperHalfPlane.J • (g • z) := by
  simpa only [axis_reflection_eq_J] using
    (HalfPlaneLine.vertical 0).reflection_commute_of_two_images g hab ha hb hga hgb z

end LowDimensionalTopology.Geometry.Hyperbolic
