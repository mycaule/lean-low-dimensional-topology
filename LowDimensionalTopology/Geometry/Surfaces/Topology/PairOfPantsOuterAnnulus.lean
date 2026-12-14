/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterPeripheral
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

/-!
# The actual outer annulus and its peripheral inclusion subgroup

The original planar pants outer patch `3/2 < ‖z‖` is literally the round annulus
inside the radius-two disk. Its actual radial retraction makes the same
radius-7/4 circle a winding-one generator of its entire fundamental group.
The actual inclusion, based through the same overlap spoke as the outer-word
proof, has image exactly `zpowers (g₁ * g₀)`.

This supplies the third genuine annular inclusion subgroup. Identification
with any supplied hyperbolic geodesic cuff remains a separate geometric step.
The radial annulus homotopy is the project's actual convex-annulus proof;
fundamental group and circle interfaces retain Mathlib/Tau Ceti attribution
in their dependency files.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap Metric
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual annular neighbourhood of the outer end of the original pants. -/
def pantsOuterPatch : Set pantsPlanarRegion := {z | (3 : ℝ) / 2 < ‖z.val‖}

theorem pantsOuterAnnulus_mem_iff (z : ℂ) :
    z ∈ convexAnnulus (ball (0 : ℂ) 2) 0 ((3 : ℝ) / 2) ↔
      z ∈ pantsPlanarRegion ∧ (3 : ℝ) / 2 < ‖z‖ := by
  change (dist z 0 < 2 ∧ (3 : ℝ) / 2 < ‖z - 0‖) ↔ _
  rw [dist_zero_right, sub_zero]
  constructor
  · rintro ⟨hn, hr⟩
    have hs := pantsModel_norm_separation z
    exact ⟨⟨hn, by linarith [hs.1], by linarith [hs.2.1]⟩, hr⟩
  · rintro ⟨hz, hr⟩
    exact ⟨hz.1, hr⟩

/-- The entire original outer patch is literally a round annulus. -/
def pantsOuterAnnulusHomeomorph :
    pantsOuterPatch ≃ₜ convexAnnulus (ball (0 : ℂ) 2) 0 ((3 : ℝ) / 2) where
  toFun z := ⟨z.val.val, (pantsOuterAnnulus_mem_iff _).mpr ⟨z.val.property, z.property⟩⟩
  invFun z := ⟨⟨z.val, ((pantsOuterAnnulus_mem_iff _).mp z.property).1⟩,
    ((pantsOuterAnnulus_mem_iff _).mp z.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem pantsOuterBall_contains_circle :
    sphere (0 : ℂ) ((7 : ℝ) / 4) ⊆ ball (0 : ℂ) 2 := by
  intro z hz
  rw [mem_sphere] at hz
  rw [mem_ball, hz]
  norm_num

/-- Its actual radial direction gives a circle homotopy equivalence. -/
def pantsOuterPatchCircleHomotopyEquiv : pantsOuterPatch ≃ₕ Circle :=
  pantsOuterAnnulusHomeomorph.toHomotopyEquiv.trans
    (convexAnnulusCircleHomotopyEquiv (ball (0 : ℂ) 2) 0 ((3 : ℝ) / 2) ((7 : ℝ) / 4)
      (convex_ball _ _) (by norm_num) (by norm_num) pantsOuterBall_contains_circle)

/-- The same genuine outer circle, now regarded as a map into its actual patch. -/
def pantsOuterPatchCircle : C(Circle, pantsOuterPatch) := by
  have hm (v : Circle) : pantsOuterCircle v ∈ pantsOuterPatch := by
    change (3 : ℝ) / 2 < ‖(7 / 4 : ℝ) • (Complex.I * (v : ℂ))‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4),
      norm_mul, Complex.norm_I, v.norm_coe]
    norm_num
  exact ⟨fun v => ⟨pantsOuterCircle v, hm v⟩, by fun_prop⟩

def pantsOuterPatchBasepoint : pantsOuterPatch := pantsOuterPatchCircle 1

def pantsOuterPatchPeripheralLoop : Path pantsOuterPatchBasepoint pantsOuterPatchBasepoint :=
  Circle.expLoop.map pantsOuterPatchCircle.continuous

theorem pantsOuterPatchCircle_retraction (v : Circle) :
    (pantsOuterPatchCircleHomotopyEquiv.toFun (pantsOuterPatchCircle v) : ℂ) =
      Complex.I * (v : ℂ) := by
  change ‖(7 / 4 : ℝ) • (Complex.I * (v : ℂ)) - 0‖⁻¹ •
    ((7 / 4 : ℝ) • (Complex.I * (v : ℂ)) - 0) = Complex.I * (v : ℂ)
  rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4),
    norm_mul, Complex.norm_I, v.norm_coe, one_mul, mul_one, smul_smul]
  norm_num

/-- This actual outer-end loop has winding one in its genuine annulus. -/
theorem pantsOuterPatchPeripheralLoop_degree :
    Circle.degree (pantsOuterPatchPeripheralLoop.map
      pantsOuterPatchCircleHomotopyEquiv.toFun.continuous) = 1 := by
  let u : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hh := Circle.degree_congr
    (pantsOuterPatchPeripheralLoop.map pantsOuterPatchCircleHomotopyEquiv.toFun.continuous)
    ((Path.refl u).mul Circle.expLoop)
      (fun t => Subtype.ext (pantsOuterPatchCircle_retraction (Circle.expLoop t)))
  rw [Circle.degree_mul, Circle.degree_refl, zero_add] at hh
  have he := Circle.fundamentalGroupMulEquiv_expLoop
  rw [Circle.fundamentalGroupMulEquiv_fromPath] at he
  exact hh.trans (congrArg Multiplicative.toAdd he)

/-- Winding is computed by the actual outer-patch radial retraction. -/
def pantsOuterPatchWindingEquiv :
    FundamentalGroup pantsOuterPatch pantsOuterPatchBasepoint ≃* Multiplicative ℤ :=
  (pantsOuterPatchCircleHomotopyEquiv.fundamentalGroupMulEquiv pantsOuterPatchBasepoint).trans
    (Circle.fundamentalGroupMulEquiv _)

theorem pantsOuterPatchPeripheralLoop_winding :
    pantsOuterPatchWindingEquiv
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsOuterPatchPeripheralLoop)) =
      Multiplicative.ofAdd (1 : ℤ) := by
  unfold pantsOuterPatchWindingEquiv
  rw [MulEquiv.trans_apply, ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_eq_map_apply,
    TauCeti.FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath,
    pantsOuterPatchPeripheralLoop_degree]

/-- The full fundamental group of this actual outer-end patch is generated by
its literal once-around circle, without a generation certificate as input. -/
theorem pantsOuterPatchPeripheralLoop_zpowers :
    Subgroup.zpowers (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk pantsOuterPatchPeripheralLoop)) = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro a
  refine ⟨(pantsOuterPatchWindingEquiv a).toAdd, ?_⟩
  apply pantsOuterPatchWindingEquiv.injective
  rw [map_zpow, pantsOuterPatchPeripheralLoop_winding]
  simp only [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]

/-- The actual inclusion of the outer end, followed by actual basepoint change
along the same original overlap spoke. -/
def pantsOuterPatchInclusionAtBase :
    FundamentalGroup pantsOuterPatch pantsOuterPatchBasepoint →*
      FundamentalGroup pantsPlanarRegion pantsPlanarBasepoint :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath pantsOuterTopSpoke).symm.toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.subtypeVal pantsOuterPatch) pantsOuterPatchBasepoint)

theorem pantsOuterPatchInclusionAtBase_generator :
    pantsOuterPatchInclusionAtBase (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk pantsOuterPatchPeripheralLoop)) =
      pantsAnnularInclusionGenerator 1 * pantsAnnularInclusionGenerator 0 := by
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath pantsOuterTopSpoke).symm
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsOuterLoop)) = _
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  exact pantsOuterBasedLoop_class

/-- The third peripheral cyclic subgroup is the inclusion image of the actual
outer annulus, not a subgroup named after an unproved cuff identification. -/
theorem pantsOuterPatchInclusionAtBase_range :
    pantsOuterPatchInclusionAtBase.range =
      Subgroup.zpowers (pantsAnnularInclusionGenerator 1 * pantsAnnularInclusionGenerator 0) := by
  apply le_antisymm
  · rintro g ⟨a, rfl⟩
    have ha : a ∈ Subgroup.zpowers (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk pantsOuterPatchPeripheralLoop)) := by
      rw [pantsOuterPatchPeripheralLoop_zpowers]
      exact Subgroup.mem_top a
    obtain ⟨n, hn⟩ := ha
    refine ⟨n, ?_⟩
    rw [← hn, map_zpow, pantsOuterPatchInclusionAtBase_generator]
  · rintro g ⟨n, rfl⟩
    refine ⟨(FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsOuterPatchPeripheralLoop)) ^ n, ?_⟩
    rw [map_zpow, pantsOuterPatchInclusionAtBase_generator]

end LowDimensionalTopology.Geometry.Surfaces
