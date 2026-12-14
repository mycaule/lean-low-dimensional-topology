module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.KleinDeckMatrices
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveLineAgreement
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.KleinLinePlanes
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.LocalProjectivities

@[expose] public section
noncomputable section

open Set Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic

abbrev pointColumn (z : ℍ) : Plane := complexAffineLift (halfPlaneKleinCoordinate z)

theorem pointColumn_ne (z : ℍ) : pointColumn z ≠ 0 :=
  fun h => one_ne_zero (show (1 : ℝ) = 0 from congrFun h 2)

theorem pointColumn_injective : Function.Injective pointColumn :=
  fun _ _ h => halfPlaneKleinCoordinate_injective (Complex.ext (congrFun h 0) (congrFun h 1))

theorem nativeLine_span_pair (L : HalfPlaneLine) {x y z : ℍ} (hxy : x ≠ y)
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    ∃ a b : ℝ, a • pointColumn x + b • pointColumn y = pointColumn z := by
  have hi : LinearIndependent ℝ ![pointColumn x, pointColumn y] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b he
    have h₂ := congrFun he (2 : Fin 3)
    change a*1 + b*1 = 0 at h₂
    have hb : b = -a := by linarith
    rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at he
    have ha := (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (pointColumn_injective.ne hxy))
    exact ⟨ha, by simp [hb, ha]⟩
  obtain ⟨P, hP, hL⟩ := exists_kleinLinePlane L
  have h := Projectivization.line_unique' (pointColumn_ne x) (pointColumn_ne y) hi P hP
    ((Submodule.mk_mem_projectivization_iff P (pointColumn_ne x)).mpr ((hL _).mp hx))
    ((Submodule.mk_mem_projectivization_iff P (pointColumn_ne y)).mpr ((hL _).mp hy))
  exact Submodule.mem_span_pair.mp (h ▸ (hL _).mp hz)

structure NativeLineChart (L : HalfPlaneLine) where
  ell : Plane →ₗ[ℝ] ℝ
  embed : Line →ₗ[ℝ] Plane
  read : Plane →ₗ[ℝ] Line
  read_embed : ∀ u, read (embed u) = u
  embed_mem : ∀ u, ell (embed u) = 0
  embed_read : ∀ v, ell v = 0 → embed (read v) = v
  carrier : ∀ z, z ∈ L.carrier ↔ ell (pointColumn z) = 0
  finite : ∀ z ∈ L.carrier, read (pointColumn z) 1 ≠ 0

private def chartEmbed (x y r : ℝ) : Line →ₗ[ℝ] Plane :=
  (!![-y / (x^2 + y^2), x*r / (x^2 + y^2);
       x / (x^2 + y^2), y*r / (x^2 + y^2); 0, 1] : Matrix (Fin 3) (Fin 2) ℝ).mulVecLin

private def chartRead (x y : ℝ) : Plane →ₗ[ℝ] Line :=
  (!![-y, x, 0; 0, 0, 1] : Matrix (Fin 2) (Fin 3) ℝ).mulVecLin

theorem exists_nativeLineChart (L : HalfPlaneLine) : Nonempty (NativeLineChart L) := by
  obtain ⟨a, r, ha, hL⟩ := L.klein_affine_equation
  let x := a.re
  let y := a.im
  have hd : x^2 + y^2 ≠ 0 := by
    simpa only [x, y, pow_two, Complex.normSq_apply] using (Complex.normSq_pos.mpr ha).ne'
  refine ⟨⟨affineForm a r, chartEmbed x y r, chartRead x y, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u
    funext i
    fin_cases i <;> simp [chartRead, chartEmbed, mulVec, dotProduct, Fin.sum_univ_succ]
    field_simp [hd]
    ring
  · intro u
    change x * (chartEmbed x y r u) 0 + y * (chartEmbed x y r u) 1 -
      r * (chartEmbed x y r u) 2 = 0
    simp [chartEmbed, mulVec, dotProduct, Fin.sum_univ_succ]
    field_simp [hd]; ring
  · intro v hv
    change x * v 0 + y * v 1 - r * v 2 = 0 at hv
    funext i
    fin_cases i
    · simp [chartEmbed, chartRead, mulVec, dotProduct, Fin.sum_univ_succ]
      field_simp [hd]
      linear_combination -x * hv
    · simp [chartEmbed, chartRead, mulVec, dotProduct, Fin.sum_univ_succ]
      field_simp [hd]
      linear_combination -y * hv
    · simp [chartEmbed, chartRead, mulVec, dotProduct, Fin.sum_univ_succ]
  · intro z
    rw [hL, affineForm_column, sub_eq_zero]
  · intro z _
    simp [chartRead, mulVec, dotProduct, Fin.sum_univ_succ, pointColumn, complexAffineLift]

namespace NativeLineChart

variable {L : HalfPlaneLine} (c : NativeLineChart L)

def coord (z : ℍ) : ℝ := c.read (pointColumn z) 0 / c.read (pointColumn z) 1

theorem read_column (z : ℍ) (hz : z ∈ L.carrier) :
    c.read (pointColumn z) = c.read (pointColumn z) 1 • param (c.coord z) := by
  let v := c.read (pointColumn z)
  have hd := c.finite z hz
  funext i
  fin_cases i
  · change v 0 = v 1 * (v 0 / v 1)
    rw [mul_comm (v 1), div_mul_cancel₀ _ hd]
  · change v 1 = v 1 * 1
    rw [mul_one]

theorem embed_column (z : ℍ) (hz : z ∈ L.carrier) :
    pointColumn z = c.read (pointColumn z) 1 • c.embed (param (c.coord z)) := by
  calc
    pointColumn z = c.embed (c.read (pointColumn z)) := (c.embed_read _ ((c.carrier z).mp hz)).symm
    _ = _ := (congrArg c.embed (c.read_column z hz)).trans (c.embed.map_smul _ _)

theorem embed_injective : Function.Injective c.embed :=
  (show Function.LeftInverse c.read c.embed from c.read_embed).injective

theorem read_injOn : InjOn c.read (LinearMap.ker c.ell : Set Plane) := by
  intro u hu v hv he
  rw [← c.embed_read u hu, ← c.embed_read v hv, he]

theorem coord_injOn : InjOn c.coord L.carrier := by
  intro x hx y hy he
  let a := c.read (pointColumn x) 1
  let b := c.read (pointColumn y) 1
  have hab : b • pointColumn x = a • pointColumn y := by
    calc
      b • pointColumn x = b • (a • c.embed (param (c.coord x))) :=
        congrArg (b • ·) (c.embed_column x hx)
      _ = a • (b • c.embed (param (c.coord y))) := by rw [he, smul_comm]
      _ = a • pointColumn y := congrArg (a • ·) (c.embed_column y hy).symm
  have h₂ := congrFun hab (2 : Fin 3)
  change b * 1 = a * 1 at h₂
  have heq : b = a := by simpa only [mul_one] using h₂
  rw [heq] at hab
  exact pointColumn_injective (smul_right_injective Plane (c.finite x hx) hab)

end NativeLineChart

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
