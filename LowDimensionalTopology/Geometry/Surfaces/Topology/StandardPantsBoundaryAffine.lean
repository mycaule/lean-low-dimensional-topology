/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalClosedPantsBoundaryClocks
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OpenPartialLocalOrientation

/-! The actual complex affine extensions of the three standard boundary
clocks. Their positive local orientations and the local physical pants
sides follow from the displayed formulas for the original planar pants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

def pantsBoundaryAffineCenter (i : Fin 3) : ℂ :=
  if i = 0 then 0 else if i = 1 then -1 else 1

def pantsBoundaryAffineScale (i : Fin 3) : ℂ :=
  if i = 0 then 2 * Complex.I else if i = 1 then 1 / 2 else -(1 / 2)

theorem pantsBoundaryAffineScale_ne_zero (i : Fin 3) : pantsBoundaryAffineScale i ≠ 0 := by
  fin_cases i <;> norm_num [pantsBoundaryAffineScale, Complex.I_ne_zero]

/-- The same literal counterclockwise clock, extended complex affinely
to the whole plane. -/
def pantsBoundaryAffine (i : Fin 3) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (pantsBoundaryAffineScale i) (pantsBoundaryAffineScale_ne_zero i)).trans
    (Homeomorph.addLeft (pantsBoundaryAffineCenter i))

@[simp] theorem pantsBoundaryAffine_apply (i : Fin 3) (z : ℂ) :
    pantsBoundaryAffine i z = pantsBoundaryAffineCenter i + pantsBoundaryAffineScale i * z := rfl

@[simp] theorem pantsBoundaryAffine_circle (i : Fin 3) (v : Circle) :
    pantsBoundaryAffine i (v : ℂ) = (pantsBoundaryClock i v).val := by
  fin_cases i <;>
    simp [pantsBoundaryAffineCenter, pantsBoundaryAffineScale, Complex.real_smul] <;> ring

/-- Every original affine clock extension carries the actual standard
complex local generator positively. -/
theorem pantsBoundaryAffine_localOrientation (i : Fin 3) (z : ℂ) :
    partialHomeomorphLocalOrientationEquiv (pantsBoundaryAffine i).toOpenPartialHomeomorph z
      (mem_univ z) (complexStandardLocalOrientation z) =
      complexStandardLocalOrientation (pantsBoundaryAffine i z) := by
  have ha : RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas
      complexPlaneRiemannSurface.toRiemannAtlas (pantsBoundaryAffine i) :=
    riemannAnalyticMap_of_contMDiff_ofManifold
      (contMDiff_const.add (contMDiff_const.mul contMDiff_id))
  have hh := analyticOpenEmbedding_localOrientation_complex complexPlaneRiemannSurface
    complexPlaneRiemannSurface (pantsBoundaryAffine i) ha (pantsBoundaryAffine i).isOpenEmbedding z
  rw [complexPlane_complexHomologicalOrientation_eq_standard,
    complexPlane_complexHomologicalOrientation_eq_standard] at hh
  rw [partialHomeomorphLocalOrientationEquiv_homeomorph]
  exact hh

/-- The inverse is the actual inverse affine map, with its positive sign
proved from the unchanged forward map. -/
theorem pantsBoundaryAffine_symm_localOrientation (i : Fin 3) (z : ℂ) :
    partialHomeomorphLocalOrientationEquiv (pantsBoundaryAffine i).symm.toOpenPartialHomeomorph z
      (mem_univ z) (complexStandardLocalOrientation z) =
      complexStandardLocalOrientation ((pantsBoundaryAffine i).symm z) := by
  exact partialHomeomorphLocalOrientationEquiv_symm_positive
    (pantsBoundaryAffine i).toOpenPartialHomeomorph z (mem_univ z)
    (pantsBoundaryAffine_localOrientation i ((pantsBoundaryAffine i).symm z))

private theorem pantsBoundaryAffine_norm_zero (w : ℂ) :
    ‖pantsBoundaryAffine 0 w‖ = 2 * ‖w‖ := by
  simp [pantsBoundaryAffineCenter, pantsBoundaryAffineScale, Complex.norm_I]

private theorem pantsBoundaryAffine_norm_one (w : ℂ) :
    ‖pantsBoundaryAffine 1 w + 1‖ = (1 : ℝ) / 2 * ‖w‖ := by
  have he : pantsBoundaryAffine 1 w + 1 = (1 / 2 : ℂ) * w := by
    simp [pantsBoundaryAffineCenter, pantsBoundaryAffineScale]
  rw [he, norm_mul]
  norm_num

private theorem pantsBoundaryAffine_norm_two (w : ℂ) :
    ‖pantsBoundaryAffine 2 w - 1‖ = (1 : ℝ) / 2 * ‖w‖ := by
  have he : pantsBoundaryAffine 2 w - 1 = -(1 / 2 : ℂ) * w := by
    simp [pantsBoundaryAffineCenter, pantsBoundaryAffineScale]
  rw [he, norm_mul]
  norm_num

set_option backward.isDefEq.respectTransparency false in
/-- Near every actual labelled boundary point, the other two pants
inequalities stay strict. Thus the physical pants side is exactly the
inner unit-disk side for label zero and the outer side for labels one and
two, in these same affine clock coordinates. -/
private theorem pantsBoundaryAffine_pants_side_germ_of_norm_one
    (i : Fin 3) (x : ℂ) (hn : ‖x‖ = 1) :
    ∀ᶠ w : ℂ in 𝓝 x,
      pantsBoundaryAffine i w ∈ pantsPlanarRegion ↔
        if i = 0 then ‖w‖ < 1 else 1 < ‖w‖ := by
  fin_cases i
  · have hs := pantsModel_norm_separation (pantsBoundaryAffine 0 x)
    rw [pantsBoundaryAffine_norm_zero, hn] at hs
    have hp : Continuous (fun w : ℂ => ‖pantsBoundaryAffine 0 w + 1‖) := by fun_prop
    have hm : Continuous (fun w : ℂ => ‖pantsBoundaryAffine 0 w - 1‖) := by fun_prop
    have h₁ : ∀ᶠ w : ℂ in 𝓝 x, (1 : ℝ) / 2 < ‖pantsBoundaryAffine 0 w + 1‖ :=
      hp.continuousAt.eventually (lt_mem_nhds (by linarith [hs.1]))
    have h₂ : ∀ᶠ w : ℂ in 𝓝 x, (1 : ℝ) / 2 < ‖pantsBoundaryAffine 0 w - 1‖ :=
      hm.continuousAt.eventually (lt_mem_nhds (by linarith [hs.2.1]))
    filter_upwards [h₁, h₂] with w hw₁ hw₂
    change (‖pantsBoundaryAffine 0 w‖ < 2 ∧
      (1 : ℝ) / 2 < ‖pantsBoundaryAffine 0 w + 1‖ ∧
      (1 : ℝ) / 2 < ‖pantsBoundaryAffine 0 w - 1‖) ↔ ‖w‖ < 1
    rw [pantsBoundaryAffine_norm_zero]
    constructor
    · intro h; linarith [h.1]
    · intro h; exact ⟨by linarith, hw₁, hw₂⟩
  · have hs := pantsModel_norm_separation (pantsBoundaryAffine 1 x)
    rw [pantsBoundaryAffine_norm_one, hn] at hs
    have hupper : ‖pantsBoundaryAffine 1 x‖ < 2 := by linarith [hs.1]
    have hother : (1 : ℝ) / 2 < ‖pantsBoundaryAffine 1 x - 1‖ := by
      linarith [hs.2.2]
    have hp : Continuous (fun w : ℂ => ‖pantsBoundaryAffine 1 w‖) := by fun_prop
    have hm : Continuous (fun w : ℂ => ‖pantsBoundaryAffine 1 w - 1‖) := by fun_prop
    filter_upwards [hp.continuousAt.eventually (gt_mem_nhds hupper),
      hm.continuousAt.eventually (lt_mem_nhds hother)] with w hw₀ hw₂
    change (‖pantsBoundaryAffine 1 w‖ < 2 ∧
      (1 : ℝ) / 2 < ‖pantsBoundaryAffine 1 w + 1‖ ∧
      (1 : ℝ) / 2 < ‖pantsBoundaryAffine 1 w - 1‖) ↔ 1 < ‖w‖
    rw [pantsBoundaryAffine_norm_one]
    constructor
    · intro h; linarith [h.2.1]
    · intro h; exact ⟨hw₀, by linarith, hw₂⟩
  · have hs := pantsModel_norm_separation (pantsBoundaryAffine 2 x)
    rw [pantsBoundaryAffine_norm_two, hn] at hs
    have hupper : ‖pantsBoundaryAffine 2 x‖ < 2 := by linarith [hs.2.1]
    have hother : (1 : ℝ) / 2 < ‖pantsBoundaryAffine 2 x + 1‖ := by
      linarith [hs.2.2]
    have hp : Continuous (fun w : ℂ => ‖pantsBoundaryAffine 2 w‖) := by fun_prop
    have hm : Continuous (fun w : ℂ => ‖pantsBoundaryAffine 2 w + 1‖) := by fun_prop
    filter_upwards [hp.continuousAt.eventually (gt_mem_nhds hupper),
      hm.continuousAt.eventually (lt_mem_nhds hother)] with w hw₀ hw₁
    change (‖pantsBoundaryAffine 2 w‖ < 2 ∧
      (1 : ℝ) / 2 < ‖pantsBoundaryAffine 2 w + 1‖ ∧
      (1 : ℝ) / 2 < ‖pantsBoundaryAffine 2 w - 1‖) ↔ 1 < ‖w‖
    rw [pantsBoundaryAffine_norm_two]
    constructor
    · intro h; linarith [h.2.2]
    · intro h; exact ⟨hw₀, hw₁, by linarith⟩

/-- The physical side of the original pants near the same actual unit
boundary parameter, expressed by its literal affine clock extension. -/
theorem pantsBoundaryAffine_pants_side_germ (i : Fin 3) (v : Circle) :
    ∀ᶠ w : ℂ in 𝓝 (v : ℂ),
      pantsBoundaryAffine i w ∈ pantsPlanarRegion ↔
        if i = 0 then ‖w‖ < 1 else 1 < ‖w‖ :=
  pantsBoundaryAffine_pants_side_germ_of_norm_one i (v : ℂ) v.norm_coe

end LowDimensionalTopology.Geometry.Surfaces
