module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsModel
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ConvexAnnulusHomotopy
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Two genuine annular open patches cover the original planar pants.
Their actual overlap is convex and each patch retracts to an actual circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

def pantsLeftOuter : Set ℂ := {z | ‖z‖ < 2 ∧ z.re < (1 : ℝ) / 4}
def pantsLeftPatch : Set pantsPlanarRegion := {z | z.val.re < (1 : ℝ) / 4}
def pantsRightPatch : Set pantsPlanarRegion := {z | -(1 : ℝ) / 4 < z.val.re}

theorem pantsLeftOuter_convex : Convex ℝ pantsLeftOuter := by
  have hr : Convex ℝ {z : ℂ | z.re < (1 : ℝ) / 4} := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y).re < (1 : ℝ) / 4
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact (convex_Iio (𝕜 := ℝ) ((1 : ℝ) / 4)) hx hy ha hb hab
  simpa only [pantsLeftOuter, ball, dist_zero_right, inter_def, mem_ofPred_eq] using
    (convex_ball (0 : ℂ) 2).inter hr

theorem pantsLeftOuter_contains_circle : sphere (-1 : ℂ) ((3 : ℝ) / 4) ⊆ pantsLeftOuter := by
  intro z hz
  have hn : ‖z + 1‖ = (3 : ℝ) / 4 := by simpa [mem_sphere, dist_eq_norm] using hz
  have hnorm := (pantsModel_norm_separation z).1
  have hre : z.re + 1 ≤ ‖z + 1‖ := by
    simpa only [Complex.add_re, Complex.one_re] using
      (le_abs_self (z + 1).re).trans (Complex.abs_re_le_norm (z + 1))
  exact ⟨by linarith, by linarith⟩

private theorem right_hole_far_of_left (z : ℂ) (hz : z.re < (1 : ℝ) / 4) :
    (1 : ℝ) / 2 < ‖z - 1‖ := by
  have h : 1 - z.re ≤ ‖z - 1‖ := by
    have h' := (neg_le_abs (z - 1).re).trans (Complex.abs_re_le_norm (z - 1))
    simpa only [Complex.sub_re, Complex.one_re, neg_sub] using h'
  linarith

/-- The left patch is literally a convex outer region minus its one closed inner disk. -/
theorem pantsLeftAnnulus_mem_iff (z : ℂ) :
    z ∈ convexAnnulus pantsLeftOuter (-1) ((1 : ℝ) / 2) ↔
      z ∈ pantsPlanarRegion ∧ z.re < (1 : ℝ) / 4 := by
  constructor
  · rintro ⟨⟨hn, hre⟩, hleft⟩
    exact ⟨⟨hn, by simpa using hleft, right_hole_far_of_left z hre⟩, hre⟩
  · rintro ⟨⟨hn, hleft, _hright⟩, hre⟩
    exact ⟨⟨hn, hre⟩, by simpa using hleft⟩

def pantsLeftAnnulusHomeomorph :
    pantsLeftPatch ≃ₜ convexAnnulus pantsLeftOuter (-1) ((1 : ℝ) / 2) where
  toFun z := ⟨z.val.val, (pantsLeftAnnulus_mem_iff _).mpr ⟨z.val.property, z.property⟩⟩
  invFun z := ⟨⟨z.val, ((pantsLeftAnnulus_mem_iff _).mp z.property).1⟩,
    ((pantsLeftAnnulus_mem_iff _).mp z.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The entire original left patch, with inherited topology, has circle homotopy type. -/
def pantsLeftPatchCircleHomotopyEquiv : pantsLeftPatch ≃ₕ Circle :=
  pantsLeftAnnulusHomeomorph.toHomotopyEquiv.trans
    (convexAnnulusCircleHomotopyEquiv pantsLeftOuter (-1) ((1 : ℝ) / 2) ((3 : ℝ) / 4)
      pantsLeftOuter_convex (by norm_num) (by norm_num) pantsLeftOuter_contains_circle)

theorem pantsPlanarRegion_neg_iff (z : ℂ) : -z ∈ pantsPlanarRegion ↔ z ∈ pantsPlanarRegion := by
  have hleft : ‖-z + 1‖ = ‖z - 1‖ := by
    rw [show -z + 1 = -(z - 1) by ring, norm_neg]
  have hright : ‖-z - 1‖ = ‖z + 1‖ := by
    rw [show -z - 1 = -(z + 1) by ring, norm_neg]
  simp only [pantsPlanarRegion, mem_ofPred_eq, norm_neg, hleft, hright]
  tauto

def pantsRightLeftHomeomorph : pantsRightPatch ≃ₜ pantsLeftPatch where
  toFun z := ⟨⟨-z.val.val, (pantsPlanarRegion_neg_iff _).mpr z.val.property⟩, by
    change (-z.val.val).re < (1 : ℝ) / 4
    rw [Complex.neg_re]
    have hz := z.property
    change -(1 : ℝ) / 4 < z.val.val.re at hz
    linarith⟩
  invFun z := ⟨⟨-z.val.val, (pantsPlanarRegion_neg_iff _).mpr z.val.property⟩, by
    change -(1 : ℝ) / 4 < (-z.val.val).re
    rw [Complex.neg_re]
    have hz := z.property
    change z.val.val.re < (1 : ℝ) / 4 at hz
    linarith⟩
  left_inv z := by apply Subtype.ext; apply Subtype.ext; exact neg_neg _
  right_inv z := by apply Subtype.ext; apply Subtype.ext; exact neg_neg _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def pantsRightPatchCircleHomotopyEquiv : pantsRightPatch ≃ₕ Circle :=
  pantsRightLeftHomeomorph.toHomotopyEquiv.trans pantsLeftPatchCircleHomotopyEquiv

theorem pantsLeftPatch_isOpen : IsOpen pantsLeftPatch :=
  isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const

theorem pantsRightPatch_isOpen : IsOpen pantsRightPatch :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

theorem pantsPatches_cover : pantsLeftPatch ∪ pantsRightPatch = univ := by
  apply eq_univ_of_forall
  intro z
  change z.val.re < (1 : ℝ) / 4 ∨ -(1 : ℝ) / 4 < z.val.re
  by_cases h : z.val.re < (1 : ℝ) / 4
  · exact Or.inl h
  · right; linarith

def pantsOverlapPlane : Set ℂ :=
  {z | ‖z‖ < 2 ∧ -(1 : ℝ) / 4 < z.re ∧ z.re < (1 : ℝ) / 4}

theorem pantsOverlapPlane_convex : Convex ℝ pantsOverlapPlane := by
  have hr : Convex ℝ {z : ℂ | -(1 : ℝ) / 4 < z.re ∧ z.re < (1 : ℝ) / 4} := by
    intro x hx y hy a b ha hb hab
    change -(1 : ℝ) / 4 < (a • x + b • y).re ∧ (a • x + b • y).re < (1 : ℝ) / 4
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact (convex_Ioo (𝕜 := ℝ) (-(1 : ℝ) / 4) ((1 : ℝ) / 4)) hx hy ha hb hab
  simpa only [pantsOverlapPlane, ball, dist_zero_right, inter_def, mem_ofPred_eq] using
    (convex_ball (0 : ℂ) 2).inter hr

/-- In the true overlap both removed disks are automatically avoided. -/
theorem pantsOverlapPlane_image :
    (Subtype.val : pantsPlanarRegion → ℂ) '' (pantsLeftPatch ∩ pantsRightPatch) = pantsOverlapPlane := by
  ext z
  constructor
  · rintro ⟨z, ⟨hl, hr⟩, rfl⟩
    exact ⟨z.property.1, hr, hl⟩
  · rintro ⟨hn, hr, hl⟩
    have hleft : (1 : ℝ) / 2 < ‖z + 1‖ := by
      have hn' := (le_abs_self (z + 1).re).trans (Complex.abs_re_le_norm (z + 1))
      simp only [Complex.add_re, Complex.one_re] at hn'
      linarith
    exact ⟨⟨z, hn, hleft, right_hole_far_of_left z hl⟩, ⟨hl, hr⟩, rfl⟩

/-- The actual intersection is simply connected, as required by the full van Kampen theorem. -/
theorem pantsPatches_overlap_simplyConnected : IsSimplyConnected (pantsLeftPatch ∩ pantsRightPatch) := by
  apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  rw [pantsOverlapPlane_image]
  let : ContractibleSpace pantsOverlapPlane := pantsOverlapPlane_convex.contractibleSpace
    ⟨0, by norm_num [pantsOverlapPlane]⟩
  exact (inferInstance : SimplyConnectedSpace pantsOverlapPlane)

end LowDimensionalTopology.Geometry.Surfaces
