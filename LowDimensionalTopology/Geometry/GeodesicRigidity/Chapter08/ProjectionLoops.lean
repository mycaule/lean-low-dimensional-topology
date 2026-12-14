module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.CentralProjection
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

open Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

noncomputable section

abbrev Plane := Fin 3 → ℝ
abbrev Line := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def base (u : Line) : Plane := ![u 0, u 1, 0]

def vertex : Plane := ![0, 0, 1]

def height : Plane →ₗ[ℝ] ℝ := LinearMap.proj 2

def side (i : Fin 2) (k : ℝ) : Plane →ₗ[ℝ] ℝ :=
  height - k • LinearMap.proj i.castSucc

def sideLift (i : Fin 2) (k : ℝ) (u : Line) : Plane := ![u 0, u 1, k * u i]

theorem sideLift_mem (i : Fin 2) (k : ℝ) (u : Line) : sideLift i k u ∈ (side i k).ker := by
  fin_cases i <;> simp [LinearMap.mem_ker, sideLift, side, height]

theorem base_mem (u : Line) : base u ∈ height.ker := rfl

theorem side_vertex (i : Fin 2) (k : ℝ) : side i k vertex = 1 := by
  fin_cases i <;> simp [side, height, vertex]

theorem project_to_side (i : Fin 2) (k : ℝ) (u : Line) :
    centralProjection (side i k) vertex (base u) = sideLift i k u := by
  rw [centralProjection_apply, side_vertex]
  funext j
  fin_cases i <;> fin_cases j <;> simp [side, height, base, sideLift, vertex]

def zeroCenter (k : ℝ) (T : Mat) : Plane :=
  ![(T 1 1 - T 0 0) / k, -(T 1 0) / k, T 1 1]

def infinityCenter (k : ℝ) (T : Mat) : Plane :=
  ![-(T 0 1) / k, (T 0 0 - T 1 1) / k, T 0 0]

theorem zeroCenter_off_lines {k : ℝ} (hk : k ≠ 0) {T : Mat} (hfix : T 0 1 = 0)
    (hT : T.det ≠ 0) :
    height (zeroCenter k T) ≠ 0 ∧ side 0 k (zeroCenter k T) ≠ 0 := by
  have h : T 0 0 * T 1 1 ≠ 0 := by simpa only [det_fin_two, hfix, zero_mul, sub_zero] using hT
  have he : side 0 k (zeroCenter k T) = T 0 0 := by
    change T 1 1 - k * ((T 1 1 - T 0 0) / k) = T 0 0
    field_simp [hk]
    ring
  rw [he]
  exact ⟨(mul_ne_zero_iff.mp h).2, (mul_ne_zero_iff.mp h).1⟩

theorem infinityCenter_off_lines {k : ℝ} (hk : k ≠ 0) {T : Mat} (hfix : T 1 0 = 0)
    (hT : T.det ≠ 0) :
    height (infinityCenter k T) ≠ 0 ∧ side 1 k (infinityCenter k T) ≠ 0 := by
  have h : T 0 0 * T 1 1 ≠ 0 := by simpa only [det_fin_two, hfix, mul_zero, sub_zero] using hT
  have he : side 1 k (infinityCenter k T) = T 1 1 := by
    change T 0 0 - k * ((T 0 0 - T 1 1) / k) = T 1 1
    field_simp [hk]
    ring
  rw [he]
  exact ⟨(mul_ne_zero_iff.mp h).1, (mul_ne_zero_iff.mp h).2⟩

theorem project_from_zero_side {k : ℝ} (hk : k ≠ 0) {T : Mat} (hfix : T 0 1 = 0) (u : Line) :
    centralProjection height (zeroCenter k T) (sideLift 0 k u) = base (T.mulVec u) := by
  rw [centralProjection_apply]
  funext j
  fin_cases j <;>
    simp [height, zeroCenter, sideLift, base, mulVec, dotProduct, Fin.sum_univ_two, hfix] <;>
    field_simp [hk] <;> ring

theorem project_from_infinity_side {k : ℝ} (hk : k ≠ 0) {T : Mat} (hfix : T 1 0 = 0) (u : Line) :
    centralProjection height (infinityCenter k T) (sideLift 1 k u) = base (T.mulVec u) := by
  rw [centralProjection_apply]
  funext j
  fin_cases j <;>
    simp [height, infinityCenter, sideLift, base, mulVec, dotProduct, Fin.sum_univ_two, hfix] <;>
    field_simp [hk] <;> ring

theorem fixes_zero_iff {T : Mat} (hT : T.det ≠ 0) :
    (∃ s : ℝ, s ≠ 0 ∧ T.mulVec ![0, 1] = s • ![0, 1]) ↔ T 0 1 = 0 := by
  constructor
  · rintro ⟨s, _, he⟩
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun he 0
  · intro h
    have hd : T 0 0 * T 1 1 ≠ 0 := by simpa [det_fin_two, h] using hT
    refine ⟨T 1 1, (mul_ne_zero_iff.mp hd).2, ?_⟩
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]

theorem fixes_infinity_iff {T : Mat} (hT : T.det ≠ 0) :
    (∃ s : ℝ, s ≠ 0 ∧ T.mulVec ![1, 0] = s • ![1, 0]) ↔ T 1 0 = 0 := by
  constructor
  · rintro ⟨s, _, he⟩
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun he 1
  · intro h
    have hd : T 0 0 * T 1 1 ≠ 0 := by simpa [det_fin_two, h] using hT
    refine ⟨T 0 0, (mul_ne_zero_iff.mp hd).1, ?_⟩
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]

def lower (M : Mat) : Mat := !![M 1 1, 0; M 1 0, M 1 1]

def upper (M : Mat) : Mat := !![M.det, M 0 1 * M 1 1; 0, (M 1 1) ^ 2]

theorem upper_mul_lower (M : Mat) : upper M * lower M = (M 1 1) ^ 2 • M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, det_fin_two] <;> ring

theorem normalized_upper_mul_lower {M : Mat} (hd : M 1 1 ≠ 0) :
    (((M 1 1) ^ 2)⁻¹ • upper M) * lower M = M := by
  rw [Matrix.smul_mul, upper_mul_lower, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hd), one_smul]

theorem factor_dets {M : Mat} (hd : M 1 1 ≠ 0) (hM : M.det ≠ 0) :
    (lower M).det ≠ 0 ∧ (upper M).det ≠ 0 := by
  have h₁ : (lower M).det = M 1 1 * M 1 1 := by simp [lower, det_fin_two_of]
  have h₂ : (upper M).det = M.det * (M 1 1) ^ 2 := by simp [upper, det_fin_two_of]
  rw [h₁, h₂]
  exact ⟨mul_ne_zero hd hd, mul_ne_zero hM (pow_ne_zero _ hd)⟩

@[simp] theorem lower_one : lower 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]

@[simp] theorem upper_one : upper 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

@[simp] theorem zeroCenter_one (k : ℝ) : zeroCenter k 1 = vertex := by
  funext i
  fin_cases i <;> simp [zeroCenter, vertex]

@[simp] theorem infinityCenter_one (k : ℝ) : infinityCenter k 1 = vertex := by
  funext i
  fin_cases i <;> simp [infinityCenter, vertex]

theorem continuous_lower : Continuous lower := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [lower] <;> fun_prop

theorem continuous_upper : Continuous upper := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [upper] <;> fun_prop

theorem continuousAt_normalized_upper {M : Mat} (hd : M 1 1 ≠ 0) :
    ContinuousAt (fun N : Mat => ((N 1 1) ^ 2)⁻¹ • upper N) M := by
  have hc : Continuous fun N : Mat => N 1 1 := continuous_id.matrix_elem 1 1
  exact ((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hd)).smul continuous_upper.continuousAt

theorem continuous_zeroCenter (k : ℝ) : Continuous (zeroCenter k) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [zeroCenter] <;> fun_prop

theorem continuous_infinityCenter (k : ℝ) : Continuous (infinityCenter k) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [infinityCenter] <;> fun_prop

theorem four_projections {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) (M : Mat) (u : Line) :
    centralProjection height (infinityCenter m (upper M))
      (centralProjection (side 1 m) vertex
        (centralProjection height (zeroCenter k (lower M))
          (centralProjection (side 0 k) vertex (base u)))) = base ((M 1 1) ^ 2 • M.mulVec u) := by
  rw [project_to_side, project_from_zero_side hk (T := lower M) rfl,
    project_to_side, project_from_infinity_side hm (T := upper M) rfl, mulVec_mulVec,
    upper_mul_lower, smul_mulVec]

def centersOffLines (k m : ℝ) (M : Mat) : Prop :=
  height vertex ≠ 0 ∧ side 0 k vertex ≠ 0 ∧ side 1 m vertex ≠ 0 ∧
    (height (zeroCenter k (lower M)) ≠ 0 ∧ side 0 k (zeroCenter k (lower M)) ≠ 0) ∧
    (height (infinityCenter m (upper M)) ≠ 0 ∧ side 1 m (infinityCenter m (upper M)) ≠ 0)

theorem four_centers_off_lines {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0) {M : Mat}
    (hd : M 1 1 ≠ 0) (hM : M.det ≠ 0) : centersOffLines k m M := by
  obtain ⟨hl, hu⟩ := factor_dets hd hM
  exact ⟨one_ne_zero, (side_vertex 0 k).trans_ne one_ne_zero,
    (side_vertex 1 m).trans_ne one_ne_zero, zeroCenter_off_lines hk (T := lower M) rfl hl,
    infinityCenter_off_lines hm (T := upper M) rfl hu⟩

theorem centralProjection_changeFrame (E : Plane ≃ₗ[ℝ] Plane) (ell : Plane →ₗ[ℝ] ℝ) (q u : Plane) :
    centralProjection (ell.comp E.symm.toLinearMap) (E q) (E u) =
      E (centralProjection ell q u) := by
  simp only [centralProjection_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_sub, map_smul]

end

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
