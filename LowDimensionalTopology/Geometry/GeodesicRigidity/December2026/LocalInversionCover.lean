module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticOperations
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticTranslation
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.LocalProjectiveConjugacy
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Set Filter
open scoped MatrixGroups Topology OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

def affineProjectivity (a b : ℝ) (ha : a ≠ 0) : PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, 1] (by simpa using ha))

theorem affineProjectivity_apply (a b : ℝ) (ha : a ≠ 0) (x : ℝ) :
    affineProjectivity a b ha • (x : OnePoint ℝ) = ((a * x + b : ℝ) : OnePoint ℝ) := by
  simp [affineProjectivity, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem additive_rat_mul (B : ℝ →+ ℝ) (q : ℚ) (x : ℝ) :
    B ((q : ℝ) * x) = (q : ℝ) * B x := by
  simpa only [Rat.smul_def, smul_eq_mul] using map_rat_smul B q x

private def lowerShear (s : ℝ) : GL (Fin 2) ℝ where
  val := !![1, 0; s, 1]
  inv := !![1, 0; -s, 1]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp

private theorem continuous_lowerShear : Continuous lowerShear := by
  apply Units.continuous_iff.mpr
  constructor <;> refine continuous_matrix fun i j ↦ ?_
  · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_neg

/-- `lem:inversion`: only rational affine transports are used before and after a small shear. -/
theorem projective_inversion_cover (B : ℝ →+ ℝ) {J : Set ℝ}
    (hJ : IsOpen J) (hne : J.Nonempty)
    (hconj : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ x ∈ J, ∀ y : ℝ, g • (x : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ i, M i • (B x : OnePoint ℝ) = (B y : OnePoint ℝ)) :
    ∃ C : Set PGL(2, ℝ), C.Countable ∧ ∀ x : ℝ, x ≠ 0 →
      ∃ P ∈ C, P • (B x : OnePoint ℝ) = (B x⁻¹ : OnePoint ℝ) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  have hone : lowerShear 0 = 1 := Units.ext Matrix.one_fin_two.symm
  have hnear := (continuous_lowerShear.tendsto' 0 1 hone).eventually hconj
  have hden : ∀ᶠ s : ℝ in 𝓝 0, s * t₀ + 1 ≠ 0 :=
    ((continuous_id.mul_const t₀).add continuous_const).continuousAt.eventually_ne (by simp)
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hnear.and hden)
  obtain ⟨s, hs, hsu⟩ := exists_rat_btwn hlu.2
  have hs₀ : (s : ℝ) ≠ 0 := hs.ne'
  obtain ⟨⟨M, hM⟩, hw⟩ := hsub ⟨hlu.1.trans hs, hsu⟩
  let T (z : ℝ) := (s : ℝ)⁻¹ * z - (s : ℝ)⁻¹
  let V := T ⁻¹' J ∩ {z : ℝ | z ≠ 0}
  have hV : IsOpen V := (hJ.preimage ((continuous_const.mul continuous_id).sub continuous_const)).inter isOpen_ne
  have hT : T ((s : ℝ) * t₀ + 1) = t₀ := by dsimp [T]; field_simp; ring
  have hVn : V.Nonempty := ⟨(s : ℝ) * t₀ + 1,
    ⟨show T ((s : ℝ) * t₀ + 1) ∈ J by rwa [hT], hw⟩⟩
  let A := affineProjectivity (s : ℝ)⁻¹ (-B (s : ℝ)⁻¹) (inv_ne_zero hs₀)
  let D := affineProjectivity (-(s : ℝ)) (B 1) (neg_ne_zero.mpr hs₀)
  have hlocal (z : ℝ) (hz : z ∈ V) :
      ∃ i, (D * M i * A) • (B z : OnePoint ℝ) = (B z⁻¹ : OnePoint ℝ) := by
    have hA : A • (B z : OnePoint ℝ) = (B (T z) : OnePoint ℝ) := by
      rw [affineProjectivity_apply]
      apply congrArg ((↑) : ℝ → OnePoint ℝ)
      dsimp only [T]
      rw [map_sub]
      have hr := additive_rat_mul B s⁻¹ z
      simp only [Rat.cast_inv] at hr
      rw [hr]
      rfl
    let y := T z / z
    have hdenz : (s : ℝ) * T z + 1 = z := by dsimp [T]; field_simp; ring
    have hgeo : lowerShear s • (T z : OnePoint ℝ) = (y : OnePoint ℝ) := by
      rw [OnePoint.smul_some_eq_ite]
      change (if (s : ℝ) * T z + 1 = 0 then ∞ else
        (((1 : ℝ) * T z + 0) / ((s : ℝ) * T z + 1) : ℝ)) = (y : OnePoint ℝ)
      simp only [one_mul, add_zero, hdenz, ite_eq_right hz.2]
      rfl
    obtain ⟨i, hi⟩ := hM (T z) hz.1 y hgeo
    have hback : -(s : ℝ) * y + 1 = z⁻¹ := by
      have hz₀ : z ≠ 0 := hz.2
      dsimp [y, T]
      field_simp [hs₀, hz₀]
      ring
    refine ⟨i, ?_⟩
    rw [mul_smul, mul_smul, hA, hi, affineProjectivity_apply]
    have hB : -(s : ℝ) * B y + B 1 = B z⁻¹ := by
      calc
        -(s : ℝ) * B y + B 1 = B (-(s : ℝ) * y + 1) := by
          simp only [map_add, neg_mul, map_neg, additive_rat_mul B s]
        _ = B z⁻¹ := by rw [hback]
    exact congrArg ((↑) : ℝ → OnePoint ℝ) hB
  let Q := {q : ℚ // q ≠ 0}
  let scale (q : Q) := affineProjectivity (q : ℝ) 0 (Rat.cast_ne_zero.mpr q.2)
  let family (k : Q × ℕ) := scale k.1 * (D * M k.2 * A) * scale k.1
  refine ⟨range family, countable_range _, fun x hx ↦ ?_⟩
  have hp : ((fun q : ℝ ↦ q * x) ⁻¹' V).Nonempty := by
    obtain ⟨z, hz⟩ := hVn
    exact ⟨z / x, by simpa only [mem_preimage, div_mul_cancel₀ _ hx] using hz⟩
  obtain ⟨q, hq⟩ := open_nonempty_rational (hV.preimage (continuous_id.mul_const x)) hp
  have hq₀ : q ≠ 0 := fun he ↦ hq.2 (by simp [he])
  obtain ⟨i, hi⟩ := hlocal ((q : ℝ) * x) hq
  refine ⟨family (⟨q, hq₀⟩, i), mem_range_self _, ?_⟩
  rw [mul_smul, mul_smul, affineProjectivity_apply, add_zero, ← additive_rat_mul B q, hi,
    affineProjectivity_apply, add_zero, ← additive_rat_mul B q]
  congr 1
  field_simp [Rat.cast_ne_zero.mpr hq₀, hx]

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
