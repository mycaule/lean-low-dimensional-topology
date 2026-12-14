module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.StandardScalars
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Bases

public section

open Filter Set
open scoped MatrixGroups OnePoint Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

noncomputable def reciprocalProjectivity : PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), 1; 1, 0] (by simp))

@[simp] theorem reciprocalProjectivity_smul_infty :
    reciprocalProjectivity • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  simp [reciprocalProjectivity, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

@[simp] theorem reciprocalProjectivity_smul_zero :
    reciprocalProjectivity • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
  simp [reciprocalProjectivity, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem reciprocalProjectivity_smul_coe {x : ℝ} (hx : x ≠ 0) :
    reciprocalProjectivity • (x : OnePoint ℝ) = ((x⁻¹ : ℝ) : OnePoint ℝ) := by
  simp [reciprocalProjectivity, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero,
    hx, one_div]

noncomputable def transportedInversion (B : ℝ →+ ℝ) (hB : Function.Injective B)
    (z : range (OnePoint.map B)) : range (OnePoint.map B) :=
  let e := Equiv.ofInjective (OnePoint.map B) (Option.map_injective hB)
  e (reciprocalProjectivity • e.symm z)

theorem transportedInversion_apply_map (B : ℝ →+ ℝ) (hB : Function.Injective B) (p : OnePoint ℝ) :
    (transportedInversion B hB ⟨OnePoint.map B p, mem_range_self p⟩).1 =
      OnePoint.map B (reciprocalProjectivity • p) := by
  let e := Equiv.ofInjective (OnePoint.map B) (Option.map_injective hB)
  change OnePoint.map B (reciprocalProjectivity • e.symm (e p)) = _
  rw [e.symm_apply_apply]

private noncomputable def lowerShear (s : ℝ) : GL (Fin 2) ℝ where
  val := !![1, 0; s, 1]
  inv := !![1, 0; -s, 1]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp

private theorem continuous_lowerShear : Continuous lowerShear := by
  apply Units.continuous_iff.mpr
  constructor <;> refine continuous_matrix fun i j ↦ ?_
  · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_neg

private theorem lowerShear_smul (s t : ℝ) (h : s * t + 1 ≠ 0) :
    lowerShear s • (t : OnePoint ℝ) = ((t / (s * t + 1) : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [lowerShear, h]

private theorem exists_inverse_cover_near_nonzero (B : ℝ →+ ℝ) {J : Set ℝ}
    (hJ : IsOpen J) {t₀ s u : ℝ} (ht₀ : t₀ ∈ J) (hs : s ≠ 0) (hw : s * t₀ + 1 ≠ 0)
    (hu : u ≠ 0) (M : ℕ → PGL(2, ℝ))
    (hM : ∀ t ∈ J, ∀ y : ℝ, lowerShear s • (t : OnePoint ℝ) = (y : OnePoint ℝ) →
      ∃ n, M n • (B t : OnePoint ℝ) = (B y : OnePoint ℝ))
    (haff : ∀ a b : ℝ, a ≠ 0 → ∃ A : ℕ → PGL(2, ℝ),
      ∀ x : ℝ, ∃ i, A i • (B x : OnePoint ℝ) = (B (a * x + b) : OnePoint ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ u ∈ V ∧ ∃ C : Set PGL(2, ℝ), C.Countable ∧
      ∀ z ∈ V, ∃ P ∈ C, P • (B z : OnePoint ℝ) = (B z⁻¹ : OnePoint ℝ) := by
  let k := (s * t₀ + 1) / u
  let T (z : ℝ) := (k / s) * z + -s⁻¹
  have hk : k ≠ 0 := div_ne_zero hw hu
  have hcenter : T u = t₀ := by
    dsimp [T, k]
    field_simp [hs, hu]
    ring
  have hden (z : ℝ) : s * T z + 1 = k * z := by
    dsimp [T]
    field_simp [hs]
    ring
  obtain ⟨A, hA⟩ := haff (k / s) (-s⁻¹) (div_ne_zero hk hs)
  obtain ⟨D, hD⟩ := haff (-k * s) k (mul_ne_zero (neg_ne_zero.mpr hk) hs)
  let branches (n : ℕ × ℕ × ℕ) := D n.1 * M n.2.1 * A n.2.2
  have hcont : Continuous T := (continuous_const.mul continuous_id).add continuous_const
  refine ⟨T ⁻¹' J ∩ {z : ℝ | z ≠ 0}, (hJ.preimage hcont).inter isOpen_ne,
    ⟨show T u ∈ J by rwa [hcenter], hu⟩, range branches, Set.countable_range _, ?_⟩
  intro z hz
  have hz₀ : z ≠ 0 := hz.2
  let y := T z / (k * z)
  have hden₀ : s * T z + 1 ≠ 0 := (hden z).trans_ne (mul_ne_zero hk hz₀)
  have hgeo : lowerShear s • (T z : OnePoint ℝ) = (y : OnePoint ℝ) := by
    simpa only [y, hden] using lowerShear_smul s (T z) hden₀
  have hback : -k * s * y + k = z⁻¹ := by
    dsimp [y, T]
    field_simp [hs, hk, hz₀]
    ring
  obtain ⟨i, hi⟩ := hA z
  have hi' : A i • (B z : OnePoint ℝ) = (B (T z) : OnePoint ℝ) := hi
  obtain ⟨j, hj⟩ := hM (T z) hz.1 y hgeo
  obtain ⟨l, hl⟩ := hD y
  refine ⟨branches (l, j, i), ⟨(l, j, i), rfl⟩, ?_⟩
  simp only [branches, mul_smul, hi', hj, hl, hback]

private theorem exists_countable_inversion_cover_nonzero (B : ℝ →+ ℝ)
    (hB : Function.Injective B) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (hconj : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ t ∈ J, ∀ y : ℝ, g • (t : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ n, M n • (B t : OnePoint ℝ) = (B y : OnePoint ℝ)) :
    ∃ C : Set PGL(2, ℝ), C.Countable ∧ ∀ z : ℝ, z ≠ 0 →
      ∃ P ∈ C, P • (B z : OnePoint ℝ) = (B z⁻¹ : OnePoint ℝ) := by
  classical
  have haff (a b : ℝ) (ha : a ≠ 0) : ∃ A : ℕ → PGL(2, ℝ),
      ∀ x : ℝ, ∃ i, A i • (B x : OnePoint ℝ) = (B (a * x + b) : OnePoint ℝ) := by
    obtain ⟨E, hE, he⟩ :=
      exists_additive_scalar_error_of_local_projective_conjugacy B hB hJ hne hconj a
    obtain ⟨A, _, hA⟩ := exists_affine_projective_branches_of_scalar_error B E ha hE he b
    exact ⟨A, hA⟩
  obtain ⟨t₀, ht₀⟩ := hne
  have hone : lowerShear 0 = 1 := Units.ext Matrix.one_fin_two.symm
  have hnear := (continuous_lowerShear.tendsto' 0 1 hone).eventually hconj
  have hden : ∀ᶠ s : ℝ in 𝓝 0, s * t₀ + 1 ≠ 0 :=
    ((continuous_id.mul_const t₀).add continuous_const).continuousAt.eventually_ne (by simp)
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hnear.and hden)
  obtain ⟨s, hs, hsr⟩ := exists_between hlr.2
  obtain ⟨⟨M, hM⟩, hw⟩ := hsub ⟨hlr.1.trans hs, hsr⟩
  let U := {u : ℝ // u ≠ 0}
  have hloc (u : U) := exists_inverse_cover_near_nonzero B hJ ht₀ hs.ne' hw u.2 M hM haff
  choose V hVo hcenter C hC hhit using hloc
  obtain ⟨t, ht, heq⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  refine ⟨⋃ u ∈ t, C u, ht.biUnion fun u _ ↦ hC u, fun z hz ↦ ?_⟩
  have hzV : z ∈ ⋃ u, V u := mem_iUnion.mpr ⟨⟨z, hz⟩, hcenter ⟨z, hz⟩⟩
  rw [← heq] at hzV
  obtain ⟨u, hu⟩ := mem_iUnion.mp hzV
  obtain ⟨hut, huv⟩ := mem_iUnion.mp hu
  obtain ⟨P, hp, hval⟩ := hhit u z huv
  exact ⟨P, mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hut, hp⟩⟩, hval⟩

theorem exists_global_inversion_cover_of_local_projective_conjugacy (B : ℝ →+ ℝ)
    (hB : Function.Injective B) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (hconj : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ t ∈ J, ∀ y : ℝ, g • (t : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ n, M n • (B t : OnePoint ℝ) = (B y : OnePoint ℝ)) :
    ∃ M : ℕ → PGL(2, ℝ), ∀ z : range (OnePoint.map B),
      ∃ i, M i • z.1 = (transportedInversion B hB z).1 := by
  obtain ⟨C, hC, hhit⟩ := exists_countable_inversion_cover_nonzero B hB hJ hne hconj
  obtain ⟨M, heq⟩ := (hC.insert reciprocalProjectivity).exists_eq_range
    ⟨reciprocalProjectivity, mem_insert _ _⟩
  have hmem (P : PGL(2, ℝ)) (hP : P ∈ insert reciprocalProjectivity C) : ∃ i, M i = P := by
    change P ∈ range M
    rwa [← heq]
  obtain ⟨j, hj⟩ := hmem reciprocalProjectivity (mem_insert _ _)
  refine ⟨M, ?_⟩
  rintro ⟨_, p, rfl⟩
  rw [transportedInversion_apply_map]
  induction p using OnePoint.rec with
  | infty => exact ⟨j, by simp [hj]⟩
  | coe x =>
    by_cases hx : x = 0
    · subst x
      exact ⟨j, by simp [hj]⟩
    · obtain ⟨P, hP, hv⟩ := hhit x hx
      obtain ⟨i, hi⟩ := hmem P (mem_insert_of_mem _ hP)
      exact ⟨i, by simpa only [hi, reciprocalProjectivity_smul_coe hx, OnePoint.map_some] using hv⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
