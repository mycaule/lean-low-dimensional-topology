/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsAnnularGenerators
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.Path
public import Mathlib.Topology.Subpath

/-!
# The actual outer peripheral word of the original planar pants

The radius-7/4 outer circle is cut into two actual half-circle paths. Paths in
its genuine common overlap return these paths to the original basepoint.
The opposite-hole direction extends over each filled convex patch, so its
cross-winding is zero; a nonvanishing straight homotopy gives outer winding
one. The two based patch paths are therefore exactly the positive annular
inclusion generators from van Kampen.

Their actual concatenation is homotopic to the outer circle based through the
same overlap. Mathlib's reversed fundamental-group multiplication convention
makes the negative outer peripheral word `(g₁ * g₀)⁻¹`.

Circle degree, path homotopy and fundamental-group APIs used below are from
Mathlib and vendored Tau Ceti; the latter retains its authors and Apache 2.0
license in its dependency files. No supplied hyperbolic geodesic cuff is yet
identified with one of these three ends.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces

def complexDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩

theorem complexDirection_continuous
    {Y : Type*} [TopologicalSpace Y] (f : Y → ℂ) (hf : Continuous f) (hne : ∀ y, f y ≠ 0) :
    Continuous (fun y => complexDirection (f y) (hne y)) := by
  apply Continuous.subtype_mk
  exact (hf.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (hne y))).smul hf

private theorem complexDirection_real_smul (r : ℝ) (hr : 0 < r) (z : Circle) :
    complexDirection (r • (z : ℂ)) (by
      intro h
      have hh := congrArg norm h
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, z.norm_coe, mul_one, norm_zero] at hh
      exact hr.ne' hh) = z := by
  apply Subtype.ext
  change ‖r • (z : ℂ)‖⁻¹ • (r • (z : ℂ)) = (z : ℂ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, z.norm_coe, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- Translating a genuine circle by less than its radius leaves its normalized
loop degree equal to one. The proof uses a nonvanishing straight homotopy. -/
theorem circle_direction_translated_loop_degree_one
    (r : ℝ) (c : ℂ) (u : Circle) (hc : ‖c‖ < r) :
    ∃ d : C(Circle, Circle),
      (∀ v : Circle, (d v : ℂ) = ‖r • ((u * v : Circle) : ℂ) + c‖⁻¹ •
        (r • ((u * v : Circle) : ℂ) + c)) ∧
      Circle.degree (Circle.expLoop.map d.continuous) = 1 := by
  have hr : 0 < r := (norm_nonneg c).trans_lt hc
  have hne (s : I) (v : Circle) : r • ((u * v : Circle) : ℂ) + (s : ℝ) • c ≠ 0 := by
    intro he
    have he' : r • ((u * v : Circle) : ℂ) = -((s : ℝ) • c) := eq_neg_of_add_eq_zero_left he
    have hn := congrArg norm he'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, (u * v).norm_coe, mul_one,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1] at hn
    have hbound : (s : ℝ) * ‖c‖ ≤ ‖c‖ := mul_le_of_le_one_left (norm_nonneg c) s.property.2
    linarith
  let F : C(I × Circle, Circle) :=
    ⟨fun sv => complexDirection (r • ((u * sv.2 : Circle) : ℂ) + (sv.1 : ℝ) • c) (hne sv.1 sv.2),
      complexDirection_continuous (fun sv : I × Circle =>
        r • ((u * sv.2 : Circle) : ℂ) + (sv.1 : ℝ) • c) (by fun_prop) (fun sv => hne sv.1 sv.2)⟩
  let d : C(Circle, Circle) := F.comp ⟨fun v => (1, v), by fun_prop⟩
  let γ₀ := (Path.refl u).mul Circle.expLoop
  let γ₁ := Circle.expLoop.map d.continuous
  let H : C(I × I, Circle) := F.comp ⟨fun st => (st.1, Circle.expLoop st.2), by fun_prop⟩
  have hdeg₀ : Circle.degree γ₀ = 1 := by
    rw [Circle.degree_mul, Circle.degree_refl, zero_add]
    have hh := Circle.fundamentalGroupMulEquiv_expLoop
    rw [Circle.fundamentalGroupMulEquiv_fromPath] at hh
    exact congrArg Multiplicative.toAdd hh
  have hhom : Circle.degree γ₀ = Circle.degree γ₁ := by
    apply Circle.degree_eq_of_homotopy γ₀ γ₁ H
    · intro t
      change complexDirection (r • ((u * Circle.expLoop t : Circle) : ℂ) + (0 : ℝ) • c)
        (hne 0 (Circle.expLoop t)) = u * Circle.expLoop t
      simpa only [zero_smul, add_zero] using complexDirection_real_smul r hr (u * Circle.expLoop t)
    · intro t
      rfl
    · intro s
      change F (s, Circle.expLoop 0) = F (s, Circle.expLoop 1)
      rw [Circle.expLoop.source, Circle.expLoop.target]
  refine ⟨d, ?_, hhom.symm.trans hdeg₀⟩
  intro v
  change ‖r • ((u * v : Circle) : ℂ) + (1 : ℝ) • c‖⁻¹ •
      (r • ((u * v : Circle) : ℂ) + (1 : ℝ) • c) = _
  rw [one_smul]


private theorem circle_degree_zero_of_simplyConnected
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (d : C(Y, Circle)) {y : Y} (γ : Path y y) : Circle.degree (γ.map d.continuous) = 0 := by
  have hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = (1 : FundamentalGroup Y y) :=
    Subsingleton.elim _ _
  have hh := congrArg (fun a => Circle.fundamentalGroupMulEquiv (d y)
    (FundamentalGroup.map d y a)) hγ
  rw [TauCeti.FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath,
    map_one, map_one] at hh
  exact congrArg Multiplicative.toAdd hh

/-- The left-hole radial direction on the unchanged entire planar pants. -/
def pantsLeftPeripheralDirection : C(pantsPlanarRegion, Circle) := by
  have hne (z : pantsPlanarRegion) : z.val + 1 ≠ 0 := by
    intro h
    have hn := z.property.2.1
    rw [h, norm_zero] at hn
    norm_num at hn
  exact ⟨fun z => complexDirection (z.val + 1) (hne z),
    complexDirection_continuous (fun z : pantsPlanarRegion => z.val + 1) (by fun_prop) hne⟩

/-- The actual right annular retraction uses the same half-turn as its original
patch chart, hence direction of `1-z`. -/
def pantsRightPeripheralDirection : C(pantsPlanarRegion, Circle) := by
  have hne (z : pantsPlanarRegion) : -z.val + 1 ≠ 0 := by
    intro h
    have hn := z.property.2.2
    have he : z.val - 1 = 0 := by linear_combination -h
    rw [he, norm_zero] at hn
    norm_num at hn
  exact ⟨fun z => complexDirection (-z.val + 1) (hne z),
    complexDirection_continuous (fun z : pantsPlanarRegion => -z.val + 1) (by fun_prop) hne⟩

private def pantsFilledLeftCrossDirection : C(pantsLeftOuter, Circle) := by
  have hne (z : pantsLeftOuter) : -z.val + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.zero_re] at he
    have hz := z.property.2
    linarith
  exact ⟨fun z => complexDirection (-z.val + 1) (hne z),
    complexDirection_continuous (fun z : pantsLeftOuter => -z.val + 1) (by fun_prop) hne⟩

private def pantsLeftPatchToOuter : C(pantsLeftPatch, pantsLeftOuter) :=
  ⟨fun z => ⟨z.val.val, z.val.property.1, z.property⟩, by fun_prop⟩

private def pantsRightPatchToNegOuter : C(pantsRightPatch, pantsLeftOuter) :=
  ⟨fun z => ⟨-z.val.val, by
    constructor
    · simpa only [norm_neg] using z.val.property.1
    · change (-z.val.val).re < (1 : ℝ) / 4
      rw [Complex.neg_re]
      have hz := z.property
      change -(1 : ℝ) / 4 < z.val.val.re at hz
      linarith⟩, by fun_prop⟩

/-- A loop in the left annular patch has winding zero about the other hole.
The other-hole direction extends over the filled convex left outer region. -/
theorem pantsLeftPatch_cross_degree_zero {x : pantsLeftPatch} (γ : Path x x) :
    Circle.degree (γ.map (pantsRightPeripheralDirection.continuous.comp continuous_subtype_val)) = 0 := by
  let : ContractibleSpace pantsLeftOuter := pantsLeftOuter_convex.contractibleSpace
    ⟨0, by norm_num [pantsLeftOuter]⟩
  have hh := circle_degree_zero_of_simplyConnected pantsFilledLeftCrossDirection
    (γ.map pantsLeftPatchToOuter.continuous)
  exact (Circle.degree_congr _ ((γ.map pantsLeftPatchToOuter.continuous).map
    pantsFilledLeftCrossDirection.continuous) (fun _ => rfl)).trans hh

/-- The symmetric cross-winding statement for the actual right patch. -/
theorem pantsRightPatch_cross_degree_zero {x : pantsRightPatch} (γ : Path x x) :
    Circle.degree (γ.map (pantsLeftPeripheralDirection.continuous.comp continuous_subtype_val)) = 0 := by
  let : ContractibleSpace pantsLeftOuter := pantsLeftOuter_convex.contractibleSpace
    ⟨0, by norm_num [pantsLeftOuter]⟩
  have hh := circle_degree_zero_of_simplyConnected pantsFilledLeftCrossDirection
    (γ.map pantsRightPatchToNegOuter.continuous)
  refine (Circle.degree_congr _ ((γ.map pantsRightPatchToNegOuter.continuous).map
    pantsFilledLeftCrossDirection.continuous) (fun t => ?_)).trans hh
  apply Subtype.ext
  change ‖(γ t).val.val + 1‖⁻¹ • ((γ t).val.val + 1) =
    ‖- -(γ t).val.val + 1‖⁻¹ • (- -(γ t).val.val + 1)
  rw [neg_neg]

/-- On the genuine left patch this global map is exactly the original annular
circle retraction used in van Kampen. -/
theorem pantsLeftPeripheralDirection_patch (z : pantsLeftPatch) :
    pantsLeftPeripheralDirection z.val = pantsLeftPatchCircleHomotopyEquiv.toFun z := by
  apply Subtype.ext
  change ‖z.val.val + 1‖⁻¹ • (z.val.val + 1) =
    ‖z.val.val - (-1)‖⁻¹ • (z.val.val - (-1))
  rw [sub_neg_eq_add]

theorem pantsRightPeripheralDirection_patch (z : pantsRightPatch) :
    pantsRightPeripheralDirection z.val = pantsRightPatchCircleHomotopyEquiv.toFun z := by
  apply Subtype.ext
  change ‖-z.val.val + 1‖⁻¹ • (-z.val.val + 1) =
    ‖-z.val.val - (-1)‖⁻¹ • (-z.val.val - (-1))
  rw [sub_neg_eq_add]


/-- An actual outer peripheral circle strictly inside the original planar pants. -/
def pantsOuterCircle : C(Circle, pantsPlanarRegion) := by
  have hn (v : Circle) : ‖(7 / 4 : ℝ) • (Complex.I * (v : ℂ))‖ = (7 / 4 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4),
      norm_mul, Complex.norm_I, v.norm_coe, one_mul, mul_one]
  have hm (v : Circle) : (7 / 4 : ℝ) • (Complex.I * (v : ℂ)) ∈ pantsPlanarRegion := by
    have hs := pantsModel_norm_separation ((7 / 4 : ℝ) • (Complex.I * (v : ℂ)))
    change ‖(7 / 4 : ℝ) • (Complex.I * (v : ℂ))‖ < 2 ∧ _ ∧ _
    rw [hn v] at hs ⊢
    exact ⟨by norm_num, by linarith [hs.1], by linarith [hs.2.1]⟩
  exact ⟨fun v => ⟨(7 / 4 : ℝ) • (Complex.I * (v : ℂ)), hm v⟩, by fun_prop⟩

/-- Counterclockwise outer loop, based on the positive imaginary axis. -/
def pantsOuterLoop : Path (pantsOuterCircle 1) (pantsOuterCircle 1) :=
  Circle.expLoop.map pantsOuterCircle.continuous

def pantsOuterHalfTime : I := ⟨1 / 2, by norm_num⟩

theorem pantsOuterLoop_re (t : I) :
    (pantsOuterLoop t).val.re = -(7 / 4 : ℝ) * Real.sin (2 * Real.pi * t) := by
  change ((7 / 4 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ))).re = _
  rw [Circle.expLoop_apply, Circle.coe_exp]
  simp only [Complex.smul_re, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, Complex.exp_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Real.exp_zero]
  ring_nf

theorem pantsOuterLoop_leftPatch (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    pantsOuterLoop t ∈ pantsLeftPatch := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) t.property.1 : 0 ≤ 2 * Real.pi * (t : ℝ))
    (by nlinarith [Real.pi_pos] : 2 * Real.pi * (t : ℝ) ≤ Real.pi)
  change (pantsOuterLoop t).val.re < (1 : ℝ) / 4
  rw [pantsOuterLoop_re]
  nlinarith

theorem pantsOuterLoop_rightPatch (t : I) (ht : 1 / 2 ≤ (t : ℝ)) :
    pantsOuterLoop t ∈ pantsRightPatch := by
  have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (by nlinarith [Real.pi_pos, t.property.2] : 2 * Real.pi * (t : ℝ) - 2 * Real.pi ≤ 0)
    (by nlinarith [Real.pi_pos] : -Real.pi ≤ 2 * Real.pi * (t : ℝ) - 2 * Real.pi)
  rw [Real.sin_sub_two_pi] at hs
  change -(1 : ℝ) / 4 < (pantsOuterLoop t).val.re
  rw [pantsOuterLoop_re]
  nlinarith

theorem pantsOuterCircle_base_mem_overlap :
    pantsOuterCircle 1 ∈ pantsLeftPatch ∩ pantsRightPatch := by
  change ((7 / 4 : ℝ) • (Complex.I * (1 : ℂ))).re < (1 : ℝ) / 4 ∧
    -(1 : ℝ) / 4 < ((7 / 4 : ℝ) • (Complex.I * (1 : ℂ))).re
  norm_num

theorem pantsOuterLoop_half_mem_overlap :
    pantsOuterLoop pantsOuterHalfTime ∈ pantsLeftPatch ∩ pantsRightPatch := by
  have hre : (pantsOuterLoop pantsOuterHalfTime).val.re = 0 := by
    rw [pantsOuterLoop_re]
    norm_num [pantsOuterHalfTime]
    ring_nf
    simp
  change (pantsOuterLoop pantsOuterHalfTime).val.re < (1 : ℝ) / 4 ∧
    -(1 : ℝ) / 4 < (pantsOuterLoop pantsOuterHalfTime).val.re
  rw [hre]
  norm_num

/-- The two true half-circle paths retain the actual outer circle. -/
def pantsOuterLeftArc : Path (pantsOuterCircle 1) (pantsOuterLoop pantsOuterHalfTime) :=
  (pantsOuterLoop.subpath 0 pantsOuterHalfTime).cast pantsOuterLoop.source.symm rfl

def pantsOuterRightArc : Path (pantsOuterLoop pantsOuterHalfTime) (pantsOuterCircle 1) :=
  (pantsOuterLoop.subpath pantsOuterHalfTime 1).cast rfl pantsOuterLoop.target.symm

theorem pantsOuterLeftArc_mem (t : I) : pantsOuterLeftArc t ∈ pantsLeftPatch := by
  have hz : pantsOuterLeftArc t ∈ Set.range (pantsOuterLoop.subpath 0 pantsOuterHalfTime) := ⟨t, rfl⟩
  rw [Path.range_subpath_of_le _ _ _ (by change (0 : ℝ) ≤ 1 / 2; norm_num)] at hz
  obtain ⟨u, hu, he⟩ := hz
  rw [← he]
  apply pantsOuterLoop_leftPatch
  exact hu.2

theorem pantsOuterRightArc_mem (t : I) : pantsOuterRightArc t ∈ pantsRightPatch := by
  have hz : pantsOuterRightArc t ∈ Set.range (pantsOuterLoop.subpath pantsOuterHalfTime 1) := ⟨t, rfl⟩
  rw [Path.range_subpath_of_le _ _ _ pantsOuterHalfTime.property.2] at hz
  obtain ⟨u, hu, he⟩ := hz
  rw [← he]
  apply pantsOuterLoop_rightPatch
  exact hu.1

theorem pantsOuterArcs_compose :
    (pantsOuterLeftArc.trans pantsOuterRightArc).Homotopic pantsOuterLoop := by
  apply Path.Homotopic.Quotient.eq.mp
  change (Path.Homotopic.Quotient.mk pantsOuterLeftArc).trans
    (Path.Homotopic.Quotient.mk pantsOuterRightArc) = Path.Homotopic.Quotient.mk pantsOuterLoop
  rw [pantsOuterLeftArc, pantsOuterRightArc,
    Path.Homotopic.Quotient.subpath_cast_trans, Path.subpath_zero_one]
  congr 1


theorem pantsOuterLoop_left_degree :
    Circle.degree (pantsOuterLoop.map pantsLeftPeripheralDirection.continuous) = 1 := by
  let u : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  obtain ⟨d, hd, hdeg⟩ := circle_direction_translated_loop_degree_one
    (7 / 4 : ℝ) (1 : ℂ) u (by norm_num)
  refine (Circle.degree_congr _ (Circle.expLoop.map d.continuous) (fun t => ?_)).trans hdeg
  apply Subtype.ext
  change ‖(7 / 4 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ)) + 1‖⁻¹ •
    ((7 / 4 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ)) + 1) = (d (Circle.expLoop t) : ℂ)
  rw [hd]
  rfl

theorem pantsOuterLoop_right_degree :
    Circle.degree (pantsOuterLoop.map pantsRightPeripheralDirection.continuous) = 1 := by
  let u : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, Complex.norm_I])⟩
  obtain ⟨d, hd, hdeg⟩ := circle_direction_translated_loop_degree_one
    (7 / 4 : ℝ) (1 : ℂ) u (by norm_num)
  refine (Circle.degree_congr _ (Circle.expLoop.map d.continuous) (fun t => ?_)).trans hdeg
  apply Subtype.ext
  change ‖-((7 / 4 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ))) + 1‖⁻¹ •
    (-((7 / 4 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ))) + 1) = (d (Circle.expLoop t) : ℂ)
  rw [hd]
  change _ = ‖(7 / 4 : ℝ) • (-Complex.I * (Circle.expLoop t : ℂ)) + 1‖⁻¹ •
    ((7 / 4 : ℝ) • (-Complex.I * (Circle.expLoop t : ℂ)) + 1)
  rw [neg_mul, smul_neg]

/-- A genuine path inside the common overlap, from the original basepoint. -/
def pantsOverlapSpoke (p : pantsPlanarRegion) (hp : p ∈ pantsLeftPatch ∩ pantsRightPatch) :
    Path pantsPlanarBasepoint p := by
  let : SimplyConnectedSpace ↥(pantsLeftPatch ∩ pantsRightPatch) := pantsPatches_overlap_simplyConnected
  exact (PathConnectedSpace.somePath
    (⟨pantsPlanarBasepoint, pantsPlanarBasepoint_mem_overlap⟩ : ↥(pantsLeftPatch ∩ pantsRightPatch))
    ⟨p, hp⟩).map continuous_subtype_val

theorem pantsOverlapSpoke_mem (p : pantsPlanarRegion)
    (hp : p ∈ pantsLeftPatch ∩ pantsRightPatch) (t : I) :
    pantsOverlapSpoke p hp t ∈ pantsLeftPatch ∩ pantsRightPatch := by
  let : SimplyConnectedSpace ↥(pantsLeftPatch ∩ pantsRightPatch) := pantsPatches_overlap_simplyConnected
  exact ((PathConnectedSpace.somePath
    (⟨pantsPlanarBasepoint, pantsPlanarBasepoint_mem_overlap⟩ : ↥(pantsLeftPatch ∩ pantsRightPatch))
    ⟨p, hp⟩) t).property

def pantsOuterTopSpoke : Path pantsPlanarBasepoint (pantsOuterCircle 1) :=
  pantsOverlapSpoke _ pantsOuterCircle_base_mem_overlap

def pantsOuterBottomSpoke : Path pantsPlanarBasepoint (pantsOuterLoop pantsOuterHalfTime) :=
  pantsOverlapSpoke _ pantsOuterLoop_half_mem_overlap

/-- The actual outer circle conjugated to the unchanged common basepoint. -/
def pantsOuterBasedLoop : Path pantsPlanarBasepoint pantsPlanarBasepoint :=
  pantsOuterTopSpoke.trans (pantsOuterLoop.trans pantsOuterTopSpoke.symm)

/-- Based left and right peripheral loops follow the genuine half outer circles
and return through the common overlap. -/
def pantsLeftBasedLoop : Path pantsPlanarBasepoint pantsPlanarBasepoint :=
  pantsOuterTopSpoke.trans (pantsOuterLeftArc.trans pantsOuterBottomSpoke.symm)

def pantsRightBasedLoop : Path pantsPlanarBasepoint pantsPlanarBasepoint :=
  pantsOuterBottomSpoke.trans (pantsOuterRightArc.trans pantsOuterTopSpoke.symm)

theorem pantsLeftBasedLoop_mem (t : I) : pantsLeftBasedLoop t ∈ pantsLeftPatch := by
  have hh : Set.range pantsLeftBasedLoop ⊆ pantsLeftPatch := by
    rw [pantsLeftBasedLoop, Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset
      (Set.range_subset_iff.mpr (fun s => (pantsOverlapSpoke_mem _ _ s).1))
      (union_subset (Set.range_subset_iff.mpr pantsOuterLeftArc_mem)
        (Set.range_subset_iff.mpr (fun s => (pantsOverlapSpoke_mem _ _ s).1)))
  exact hh (Set.mem_range_self t)

theorem pantsRightBasedLoop_mem (t : I) : pantsRightBasedLoop t ∈ pantsRightPatch := by
  have hh : Set.range pantsRightBasedLoop ⊆ pantsRightPatch := by
    rw [pantsRightBasedLoop, Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset
      (Set.range_subset_iff.mpr (fun s => (pantsOverlapSpoke_mem _ _ s).2))
      (union_subset (Set.range_subset_iff.mpr pantsOuterRightArc_mem)
        (Set.range_subset_iff.mpr (fun s => (pantsOverlapSpoke_mem _ _ s).2)))
  exact hh (Set.mem_range_self t)

/-- The loops themselves in the actual annular patches, with their original
basepoint proof and original inclusion into the pants. -/
def pantsLeftPatchPeripheralLoop : Path (pantsAnnularPatchBasepoint 0) (pantsAnnularPatchBasepoint 0) where
  toFun t := ⟨pantsLeftBasedLoop t, pantsLeftBasedLoop_mem t⟩
  continuous_toFun := pantsLeftBasedLoop.continuous.subtype_mk _
  source' := Subtype.ext pantsLeftBasedLoop.source
  target' := Subtype.ext pantsLeftBasedLoop.target

def pantsRightPatchPeripheralLoop : Path (pantsAnnularPatchBasepoint 1) (pantsAnnularPatchBasepoint 1) where
  toFun t := ⟨pantsRightBasedLoop t, pantsRightBasedLoop_mem t⟩
  continuous_toFun := pantsRightBasedLoop.continuous.subtype_mk _
  source' := Subtype.ext pantsRightBasedLoop.source
  target' := Subtype.ext pantsRightBasedLoop.target

private theorem based_split_loop_homotopic
    {Y : Type*} [TopologicalSpace Y] {o a b : Y}
    (T : Path o a) (B : Path o b) (L : Path a b) (R : Path b a) :
    ((T.trans (L.trans B.symm)).trans (B.trans (R.trans T.symm))).Homotopic
      (T.trans ((L.trans R).trans T.symm)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk B).symm (Path.Homotopic.Quotient.mk B),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem pantsPeripheralLoops_compose_outer :
    (pantsLeftBasedLoop.trans pantsRightBasedLoop).Homotopic pantsOuterBasedLoop := by
  exact (based_split_loop_homotopic pantsOuterTopSpoke pantsOuterBottomSpoke
    pantsOuterLeftArc pantsOuterRightArc).trans
      ((Path.Homotopic.refl pantsOuterTopSpoke).hcomp
        (pantsOuterArcs_compose.hcomp (Path.Homotopic.refl pantsOuterTopSpoke.symm)))

theorem pantsOuterBasedLoop_direction_degrees :
    Circle.degree (pantsOuterBasedLoop.map pantsLeftPeripheralDirection.continuous) = 1 ∧
    Circle.degree (pantsOuterBasedLoop.map pantsRightPeripheralDirection.continuous) = 1 := by
  constructor
  · have h := Circle.degree_symm_trans_trans
      (pantsOuterLoop.map pantsLeftPeripheralDirection.continuous)
      (pantsOuterTopSpoke.map pantsLeftPeripheralDirection.continuous).symm
    simpa only [pantsOuterBasedLoop, Path.map_trans, Path.map_symm, Path.symm_symm] using
      h.trans pantsOuterLoop_left_degree
  · have h := Circle.degree_symm_trans_trans
      (pantsOuterLoop.map pantsRightPeripheralDirection.continuous)
      (pantsOuterTopSpoke.map pantsRightPeripheralDirection.continuous).symm
    simpa only [pantsOuterBasedLoop, Path.map_trans, Path.map_symm, Path.symm_symm] using
      h.trans pantsOuterLoop_right_degree


/-- The actual two patch loops wind positively once around their own holes. -/
theorem pantsPatchPeripheralLoops_degree_one :
    Circle.degree (pantsLeftPatchPeripheralLoop.map
      (pantsAnnularPatchCircleHomotopyEquiv 0).toFun.continuous) = 1 ∧
    Circle.degree (pantsRightPatchPeripheralLoop.map
      (pantsAnnularPatchCircleHomotopyEquiv 1).toFun.continuous) = 1 := by
  have hcrossR := pantsRightPatch_cross_degree_zero pantsRightPatchPeripheralLoop
  have hcrossL := pantsLeftPatch_cross_degree_zero pantsLeftPatchPeripheralLoop
  change Circle.degree (pantsRightBasedLoop.map pantsLeftPeripheralDirection.continuous) = 0 at hcrossR
  change Circle.degree (pantsLeftBasedLoop.map pantsRightPeripheralDirection.continuous) = 0 at hcrossL
  have hsumL := Circle.degree_eq_of_homotopic
    (pantsPeripheralLoops_compose_outer.map pantsLeftPeripheralDirection)
  have hsumR := Circle.degree_eq_of_homotopic
    (pantsPeripheralLoops_compose_outer.map pantsRightPeripheralDirection)
  rw [Path.map_trans, Circle.degree_trans, hcrossR, add_zero,
    pantsOuterBasedLoop_direction_degrees.1] at hsumL
  rw [Path.map_trans, Circle.degree_trans, hcrossL, zero_add,
    pantsOuterBasedLoop_direction_degrees.2] at hsumR
  constructor
  · refine (Circle.degree_congr _ (pantsLeftBasedLoop.map pantsLeftPeripheralDirection.continuous)
      (fun t => ?_)).trans hsumL
    exact (pantsLeftPeripheralDirection_patch (pantsLeftPatchPeripheralLoop t)).symm
  · refine (Circle.degree_congr _ (pantsRightBasedLoop.map pantsRightPeripheralDirection.continuous)
      (fun t => ?_)).trans hsumR
    exact (pantsRightPeripheralDirection_patch (pantsRightPatchPeripheralLoop t)).symm

private theorem patch_class_eq_positive_of_degree_one (i : Fin 2)
    (γ : Path (pantsAnnularPatchBasepoint i) (pantsAnnularPatchBasepoint i))
    (hdegree : Circle.degree (γ.map (pantsAnnularPatchCircleHomotopyEquiv i).toFun.continuous) = 1) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = pantsAnnularPatchPositiveClass i := by
  apply (pantsAnnularPatchWindingEquiv i).injective
  rw [show pantsAnnularPatchWindingEquiv i (pantsAnnularPatchPositiveClass i) =
    Multiplicative.ofAdd (1 : ℤ) from (pantsAnnularPatchWindingEquiv i).apply_symm_apply _]
  unfold pantsAnnularPatchWindingEquiv
  rw [MulEquiv.trans_apply, ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_eq_map_apply,
    TauCeti.FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath, hdegree]

/-- The half-circle construction really produces the previously identified
positive annular inclusion generators, in the same fundamental group. -/
theorem pantsPeripheralLoops_classes :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLeftBasedLoop) =
      pantsAnnularInclusionGenerator 0 ∧
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsRightBasedLoop) =
      pantsAnnularInclusionGenerator 1 := by
  constructor
  · have hh := patch_class_eq_positive_of_degree_one 0 pantsLeftPatchPeripheralLoop
      pantsPatchPeripheralLoops_degree_one.1
    unfold pantsAnnularInclusionGenerator
    rw [← hh, TauCeti.FundamentalGroup.map_fromPath]
    rfl
  · have hh := patch_class_eq_positive_of_degree_one 1 pantsRightPatchPeripheralLoop
      pantsPatchPeripheralLoops_degree_one.2
    unfold pantsAnnularInclusionGenerator
    rw [← hh, TauCeti.FundamentalGroup.map_fromPath]
    rfl

/-- The genuine outer peripheral loop is the product of the actual two annular
inclusion classes. The order records Mathlib's fundamental-group multiplication
convention: path concatenation is represented in reverse multiplication order. -/
theorem pantsOuterBasedLoop_class :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsOuterBasedLoop) =
      pantsAnnularInclusionGenerator 1 * pantsAnnularInclusionGenerator 0 := by
  have hh := congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.mpr pantsPeripheralLoops_compose_outer)
  rw [← pantsPeripheralLoops_classes.1, ← pantsPeripheralLoops_classes.2]
  exact hh.symm

/-- The oppositely oriented, actual outer peripheral loop is the third word.
This concerns the original planar pants, rather than an abstract free-group
triple chosen after the fact. -/
theorem pantsOuterBasedLoop_inverse_class :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsOuterBasedLoop.symm) =
      (pantsAnnularInclusionGenerator 1 * pantsAnnularInclusionGenerator 0)⁻¹ := by
  rw [← pantsOuterBasedLoop_class]
  rfl

/-- The same literal three peripheral loops have the expected free-group words. -/
theorem pantsPlanarFundamentalGroupEquiv_outer :
    pantsPlanarFundamentalGroupEquiv
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsOuterBasedLoop.symm)) =
      (FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2))⁻¹ := by
  rw [pantsOuterBasedLoop_inverse_class, map_inv, map_mul,
    pantsPlanarFundamentalGroupEquiv_annularInclusionGenerator,
    pantsPlanarFundamentalGroupEquiv_annularInclusionGenerator]

end LowDimensionalTopology.Geometry.Surfaces
