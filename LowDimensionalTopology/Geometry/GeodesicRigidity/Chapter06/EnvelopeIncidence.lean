module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.CategorySlices
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.RankOneBranch
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Affine lines and homogeneous inverse images in the projective-envelope argument -/

@[expose] public section
noncomputable section

open Function Set
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope

open AnalyticZeroLines CategorySlices StraightRestrictions ZeroCurvature

abbrev Point := ℝ × ℝ
abbrev Column := Fin 3 → ℝ
abbrev Matrix3 := Matrix.GeneralLinearGroup (Fin 3) ℝ
abbrev line (l : AffineLine) := range (linePoint l)
abbrev lift (p : Point) := affineLift (coords.symm p)

def incidentForm (l : AffineLine) : Column →ₗ[ℝ] ℝ :=
  match l with
  | .inl c => LinearMap.proj 0 - c • LinearMap.proj 2
  | .inr v => LinearMap.proj 1 - v.1 • LinearMap.proj 0 - v.2 • LinearMap.proj 2

theorem mem_line_iff (l : AffineLine) (p : Point) : p ∈ line l ↔ incidentForm l (lift p) = 0 := by
  cases l with
  | inl c =>
    change p ∈ range (fun t : ℝ => (c, t)) ↔ p.1 - c * 1 = 0
    rw [mul_one, sub_eq_zero]
    exact ⟨fun ⟨_, h⟩ => (congrArg Prod.fst h).symm, fun h => ⟨p.2, Prod.ext h.symm rfl⟩⟩
  | inr v =>
    change p ∈ range (fun t => (t, v.1 * t + v.2)) ↔ p.2 - v.1 * p.1 - v.2 * 1 = 0
    constructor
    · rintro ⟨t, rfl⟩
      ring
    · intro h
      refine ⟨p.1, Prod.ext rfl ?_⟩
      change v.1 * p.1 + v.2 = p.2
      linear_combination -h

theorem analytic_incident (l : AffineLine) (p : Point) :
    AnalyticAt ℝ (fun x : Point => incidentForm l (lift x)) p := by
  cases l with
  | inl c => exact analyticAt_fst.sub (analyticAt_const.mul analyticAt_const)
  | inr v =>
    change AnalyticAt ℝ (fun x : Point => x.2 - v.1 * x.1 - v.2 * 1) p
    exact (analyticAt_snd.sub (analyticAt_const.mul analyticAt_fst)).sub
      (analyticAt_const.mul analyticAt_const)

theorem linePoint_inj (l : AffineLine) : Injective (linePoint l) := by
  cases l with
  | inl c => exact fun _ _ h => congrArg Prod.snd h
  | inr v => exact fun _ _ h => congrArg Prod.fst h

theorem linePoint_analytic (l : AffineLine) (t : ℝ) : AnalyticAt ℝ (linePoint l) t := by
  cases l with
  | inl c => exact analyticAt_const.prod analyticAt_id
  | inr v => exact analyticAt_id.prod ((analyticAt_const.mul analyticAt_id).add analyticAt_const)

theorem pencil_through_column (a : Point) (z : Column) (hn : ¬ ∃ t : ℝ, z = t • lift a) :
    {l : AffineLine | a ∈ line l ∧ incidentForm l z = 0}.Subsingleton := by
  let X := z 0 - a.1 * z 2
  let Y := z 1 - a.2 * z 2
  have hxy : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra! h
    apply hn
    refine ⟨z 2, ?_⟩
    have hx := sub_eq_zero.mp h.1
    have hy := sub_eq_zero.mp h.2
    funext i
    fin_cases i
    · change z 0 = z 2 * a.1
      exact hx.trans (mul_comm _ _)
    · change z 1 = z 2 * a.2
      exact hy.trans (mul_comm _ _)
    · change z 2 = z 2 * 1
      exact (mul_one _).symm
  have hs (m : ℝ) (h : incidentForm (pencilLine a (m : OnePoint ℝ)) z = 0) : Y = m * X := by
    change z 1 - m * z 0 - (a.2 - m * a.1) * z 2 = 0 at h
    change z 1 - a.2 * z 2 = m * (z 0 - a.1 * z 2)
    linear_combination h
  rintro l ⟨ha, hl⟩ n ⟨hb, hn'⟩
  obtain ⟨d, rfl⟩ : l ∈ range (pencilLine a) := by rw [range_pencilLine]; exact ha
  obtain ⟨e, rfl⟩ : n ∈ range (pencilLine a) := by rw [range_pencilLine]; exact hb
  induction d using OnePoint.rec with
  | infty =>
    change X = 0 at hl
    induction e using OnePoint.rec with
    | infty => rfl
    | coe m => exact False.elim ((hxy.resolve_left (fun h => h hl)) (by simpa only [hl, mul_zero] using hs m hn'))
  | coe m =>
    induction e using OnePoint.rec with
    | infty =>
      change X = 0 at hn'
      exact False.elim ((hxy.resolve_left (fun h => h hn')) (by simpa only [hn', mul_zero] using hs m hl))
    | coe n =>
      have hX : X ≠ 0 := fun he =>
        (hxy.resolve_left (fun h => h he)) (by simpa only [he, mul_zero] using hs m hl)
      have heq : m = n := mul_right_cancel₀ hX ((hs m hl).symm.trans (hs n hn'))
      rw [heq]

theorem line_inter_subsingleton {L M : AffineLine} (hne : L ≠ M) : (line L ∩ line M).Subsingleton := by
  intro p hp q hq
  by_contra h
  have hn : ¬ ∃ t : ℝ, lift q = t • lift p := by
    rintro ⟨t, ht⟩
    have hlast := congrFun ht 2
    change 1 = t * 1 at hlast
    rw [mul_one] at hlast
    rw [← hlast, one_smul] at ht
    exact h (Prod.ext (congrFun ht 0).symm (congrFun ht 1).symm)
  exact hne (pencil_through_column p (lift q) hn
    ⟨hp.1, (mem_line_iff L q).mp hq.1⟩ ⟨hp.2, (mem_line_iff M q).mp hq.2⟩)

def ActsAt (A : Matrix3) (x y : Point) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ A.val.mulVec (lift x) = t • lift y

def pull (A : Matrix3) (y : Point) : Column := A⁻¹.val.mulVec (lift y)

theorem act_pull (A : Matrix3) (y : Point) : A.val.mulVec (pull A y) = lift y := by
  change A.val.mulVec (A⁻¹.val.mulVec (lift y)) = _
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem pull_smul_of_acts {A : Matrix3} {x y : Point} (h : ActsAt A x y) :
    ∃ t : ℝ, t ≠ 0 ∧ lift x = t • pull A y := by
  obtain ⟨t, ht, hh⟩ := h
  refine ⟨t, ht, ?_⟩
  have he := congrArg (fun v : Column => A⁻¹.val.mulVec v) hh
  simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_smul, pull] using he

theorem acts_of_pull_smul {A : Matrix3} {x y : Point} {t : ℝ} (h : pull A y = t • lift x) :
    ActsAt A x y := by
  have hh := congrArg (fun v : Column => A.val.mulVec v) h
  change A.val.mulVec (pull A y) = A.val.mulVec (t • lift x) at hh
  rw [act_pull, Matrix.mulVec_smul] at hh
  have ht : t ≠ 0 := by
    intro he
    rw [he, zero_smul] at hh
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun hh 2)
  refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
  rw [hh, smul_smul, inv_mul_cancel₀ ht, one_smul]

private theorem form_nonzero (L : AffineLine) : incidentForm L ≠ 0 := by
  intro h
  cases L with
  | inl c =>
    have he := LinearMap.congr_fun h (![1, 0, 0] : Column)
    change 1 - c * 0 = 0 at he
    simp at he
  | inr v =>
    have he := LinearMap.congr_fun h (![0, 1, 0] : Column)
    change 1 - v.1 * 0 - v.2 * 0 = 0 at he
    simp at he

theorem affine_kernel {φ : Column →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {z : Point} (hz : φ (lift z) = 0) :
    ∃ L : AffineLine, ∀ p : Point, p ∈ line L ↔ φ (lift p) = 0 := by
  let A := φ (![1, 0, 0] : Column)
  let B := φ (![0, 1, 0] : Column)
  let C := φ (![0, 0, 1] : Column)
  have expand (x : Column) : φ x = x 0 * A + x 1 * B + x 2 * C := by
    have he : x = x 0 • (![1, 0, 0] : Column) + x 1 • (![0, 1, 0] : Column) +
        x 2 • (![0, 0, 1] : Column) := by
      funext i
      fin_cases i <;> simp
    calc
      φ x = φ (x 0 • (![1, 0, 0] : Column) + x 1 • (![0, 1, 0] : Column) +
          x 2 • (![0, 0, 1] : Column)) := congrArg φ he
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, A, B, C]
  have affine (p : Point) : φ (lift p) = p.1 * A + p.2 * B + C := by
    rw [expand]
    change p.1 * A + p.2 * B + 1 * C = _
    rw [one_mul]
  by_cases hB : B = 0
  · have hA : A ≠ 0 := by
      intro hA
      rw [affine, hA, hB] at hz
      have hC : C = 0 := by simpa only [mul_zero, add_zero, zero_add] using hz
      apply hφ
      apply LinearMap.ext
      intro v
      rw [expand, hA, hB, hC]
      simp
    refine ⟨.inl (-C / A), fun p => ?_⟩
    rw [mem_line_iff, affine]
    change p.1 - -C / A * 1 = 0 ↔ _
    rw [hB, mul_zero, add_zero, mul_one, sub_eq_zero, eq_div_iff hA]
    constructor <;> intro h <;> linarith
  · refine ⟨.inr (-A / B, -C / B), fun p => ?_⟩
    rw [mem_line_iff, affine]
    change p.2 - -A / B * p.1 - -C / B * 1 = 0 ↔ _
    constructor <;> intro h
    · field_simp [hB] at h
      linear_combination h
    · field_simp [hB]
      linear_combination h

theorem exists_image_line {A : Matrix3} {L : AffineLine} {y : Point}
    (hy : incidentForm L (pull A y) = 0) :
    ∃ M : AffineLine, ∀ z : Point, z ∈ line M ↔ incidentForm L (pull A z) = 0 := by
  let φ := (incidentForm L).comp A⁻¹.val.mulVecLin
  have hn : φ ≠ 0 := by
    intro hn
    apply form_nonzero L
    apply LinearMap.ext
    intro v
    change incidentForm L v = 0
    have he := LinearMap.congr_fun hn (A.val.mulVec v)
    change incidentForm L (A⁻¹.val.mulVec (A.val.mulVec v)) = 0 at he
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] using he
  exact affine_kernel hn hy

theorem on_image_line_of_acts {A : Matrix3} {L : AffineLine} {x y : Point}
    (hx : x ∈ line L) (h : ActsAt A x y) : incidentForm L (pull A y) = 0 := by
  obtain ⟨t, ht, he⟩ := pull_smul_of_acts h
  have hzero := (mem_line_iff L x).mp hx
  rw [he, map_smul, smul_eq_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left ht

end LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope
