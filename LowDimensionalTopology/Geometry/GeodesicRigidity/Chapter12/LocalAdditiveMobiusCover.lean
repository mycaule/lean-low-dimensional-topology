module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveLineAgreement
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.CountableBranches
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

open Set
open scoped MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

noncomputable def projectiveTranslation (u : ℝ) : PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.upperRightHom u)

theorem projectiveTranslation_smul_coe (u x : ℝ) :
    projectiveTranslation u • (x : OnePoint ℝ) = ((x + u : ℝ) : OnePoint ℝ) := by
  rw [projectiveTranslation, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.upperRightHom]

private theorem projectiveTranslation_smul_infty (u : ℝ) :
    projectiveTranslation u • (∞ : OnePoint ℝ) = ∞ := by
  rw [projectiveTranslation, OnePoint.pglMk_smul]
  exact OnePoint.smul_infty_eq_self_iff.mpr rfl

private noncomputable def translatedProjectivity (P : PGL(2, ℝ)) (u v : ℝ) : PGL(2, ℝ) :=
  projectiveTranslation v * P * projectiveTranslation (-u)

private theorem translatedProjectivity_smul_add {P : PGL(2, ℝ)} {x y : ℝ}
    (u v : ℝ) (h : P • (x : OnePoint ℝ) = (y : OnePoint ℝ)) :
    translatedProjectivity P u v • ((x + u : ℝ) : OnePoint ℝ) =
      ((y + v : ℝ) : OnePoint ℝ) := by
  simp only [translatedProjectivity, mul_smul, projectiveTranslation_smul_coe,
    add_neg_cancel_right, h]

private theorem global_projective_cover_of_local {ι : Type*} (B : ℝ →+ ℝ) (a : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) (M : ι → PGL(2, ℝ))
    (hcover : ∀ x ∈ J, ∃ i, M i • (B x : OnePoint ℝ) = (B (a * x) : OnePoint ℝ)) :
    ∃ F : ℚ × ι → PGL(2, ℝ),
      ∀ x : ℝ, ∃ j, F j • (B x : OnePoint ℝ) = (B (a * x) : OnePoint ℝ) := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨l, u, hzu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hz)
  refine ⟨fun k ↦ translatedProjectivity (M k.2) (B (k.1 : ℝ)) (B (a * (k.1 : ℝ))), ?_⟩
  intro x
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_left (hzu.1.trans hzu.2) x)
  have hy : x - (q : ℝ) ∈ J := hsub ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := hcover _ hy
  refine ⟨(q, i), ?_⟩
  simpa only [← map_add, ← mul_add, sub_add_cancel] using
    translatedProjectivity_smul_add (B (q : ℝ)) (B (a * (q : ℝ))) hi

private theorem exists_projectivity_with_translates_in_cover {ι : Type*} [Countable ι]
    (B : ℝ →+ ℝ) (hB : Function.Injective B) (a : ℝ) (M : ι → PGL(2, ℝ))
    (hcover : ∀ x : ℝ, ∃ i, M i • (B x : OnePoint ℝ) = (B (a * x) : OnePoint ℝ)) :
    ∃ P : PGL(2, ℝ), ∀ s : ℝ, ∃ j, translatedProjectivity P (B s) (B (a * s)) = M j := by
  let hits (i : ι) : Set ℝ := {x | M i • (B x : OnePoint ℝ) = (B (a * x) : OnePoint ℝ)}
  have hwhole : (univ : Set ℝ) ⊆ ⋃ i, hits i := fun x _ ↦ mem_iUnion.mpr (hcover x)
  obtain ⟨i, hi⟩ := exists_not_countable_inter_of_subset_iUnion Set.not_countable_univ hwhole
  rw [univ_inter] at hi
  refine ⟨M i, fun s ↦ ?_⟩
  by_contra hn
  let P := translatedProjectivity (M i) (B s) (B (a * s))
  have hne (j : ι) : P ≠ M j := fun h ↦ hn ⟨j, h⟩
  have hcount := countable_pgl_agreement_with_family M hne
  let coord (x : ℝ) : OnePoint ℝ := (B (x + s) : ℝ)
  have hinj : Function.Injective coord := fun _ _ h ↦
    add_right_cancel (hB (OnePoint.coe_injective h))
  have hmaps : MapsTo coord (hits i) {z : OnePoint ℝ | ∃ j, P • z = M j • z} := by
    intro x hx
    obtain ⟨j, hj⟩ := hcover (x + s)
    have hbase : M i • (B x : OnePoint ℝ) = (B (a * x) : OnePoint ℝ) := hx
    have hshift : P • coord x = (B (a * (x + s)) : OnePoint ℝ) := by
      simpa only [P, coord, mul_add, map_add] using
        translatedProjectivity_smul_add (B s) (B (a * s)) hbase
    exact ⟨j, hshift.trans hj.symm⟩
  exact hi (hmaps.countable_of_injOn hinj.injOn hcount)

private theorem fixes_infty_of_countable_translates {ι : Type*} [Countable ι]
    (B : ℝ →+ ℝ) (hB : Function.Injective B) (a : ℝ) (M : ι → PGL(2, ℝ)) (P : PGL(2, ℝ))
    (htranslate : ∀ s : ℝ, ∃ j, translatedProjectivity P (B s) (B (a * s)) = M j) :
    P • (∞ : OnePoint ℝ) = ∞ := by
  by_contra h
  have hne : P⁻¹ • (∞ : OnePoint ℝ) ≠ ∞ := fun he ↦ h (inv_smul_eq_iff.mp he).symm
  obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.mp hne
  have hpole : P • (p : OnePoint ℝ) = ∞ := eq_inv_smul_iff.mp hp
  let poles := range (fun j ↦ (M j)⁻¹ • (∞ : OnePoint ℝ))
  let pole (s : ℝ) : OnePoint ℝ := (p + B s : ℝ)
  have hinj : Function.Injective pole := fun _ _ he ↦
    hB (add_left_cancel (OnePoint.coe_injective he))
  have hmaps : MapsTo pole univ poles := by
    intro s _
    obtain ⟨j, hj⟩ := htranslate s
    refine ⟨j, inv_smul_eq_iff.mpr ?_⟩
    simp only [← hj, pole, translatedProjectivity, mul_smul, projectiveTranslation_smul_coe,
      add_neg_cancel_right, hpole, projectiveTranslation_smul_infty]
  exact Set.not_countable_univ (hmaps.countable_of_injOn hinj.injOn (Set.countable_range _))

private theorem affine_of_fixing_infty {P : PGL(2, ℝ)} (hP : P • (∞ : OnePoint ℝ) = ∞) :
    ∃ c b : ℝ, ∀ x : ℝ, P • (x : OnePoint ℝ) = ((c * x + b : ℝ) : OnePoint ℝ) := by
  obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective P
  have hc : g 1 0 = 0 := (OnePoint.smul_infty_eq_self_iff (g := g)).mp (by
    simpa only [OnePoint.pglMk_smul] using hP)
  have hd : g 1 1 ≠ 0 := g.d_ne_zero_of_c_eq_zero hc
  refine ⟨g 0 0 / g 1 1, g 0 1 / g 1 1, fun x ↦ ?_⟩
  simp only [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite, hc, zero_mul, zero_add,
    ite_eq_right hd]
  apply congrArg ((↑) : ℝ → OnePoint ℝ)
  simp only [div_eq_mul_inv]
  ring

private theorem countable_error_of_affine_translates {ι : Type*} [Countable ι]
    (B : ℝ →+ ℝ) (a : ℝ) (M : ι → PGL(2, ℝ)) (P : PGL(2, ℝ)) (c b : ℝ)
    (hline : ∀ x : ℝ, P • (x : OnePoint ℝ) = ((c * x + b : ℝ) : OnePoint ℝ))
    (htranslate : ∀ s : ℝ, ∃ j, translatedProjectivity P (B s) (B (a * s)) = M j) :
    (range fun x : ℝ ↦ B (a * x) - c * B x).Countable := by
  let intercept (d : ℝ) : OnePoint ℝ := (b + d : ℝ)
  have hinj : Function.Injective intercept := fun _ _ h ↦ add_left_cancel (OnePoint.coe_injective h)
  have hmaps : MapsTo intercept (range fun x : ℝ ↦ B (a * x) - c * B x)
      (range fun j ↦ M j • ((0 : ℝ) : OnePoint ℝ)) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨j, hj⟩ := htranslate s
    refine ⟨j, ?_⟩
    simp only [← hj, translatedProjectivity, mul_smul, projectiveTranslation_smul_coe, zero_add,
      hline, intercept]
    apply congrArg ((↑) : ℝ → OnePoint ℝ)
    ring
  exact hmaps.countable_of_injOn hinj.injOn (Set.countable_range _)

private theorem not_countable_range_of_real_injection {f : ℝ → ℝ} (hf : Function.Injective f) :
    ¬ (range f).Countable := by
  intro hc
  apply Set.not_countable_univ (α := ℝ)
  simpa only [Set.preimage_range] using hc.preimage hf

theorem eq_of_countable_slope_errors (B : ℝ →+ ℝ) (hB : Function.Injective B) (a : ℝ)
    {c d : ℝ} (hc : (range fun x : ℝ ↦ B (a * x) - c * B x).Countable)
    (hd : (range fun x : ℝ ↦ B (a * x) - d * B x).Countable) : c = d := by
  by_contra hne
  have hinj : Function.Injective (fun x : ℝ ↦ (c - d) * B x) :=
    (mul_right_injective₀ (sub_ne_zero.mpr hne)).comp hB
  apply not_countable_range_of_real_injection hinj
  refine (hd.image2 hc (fun u v : ℝ ↦ u - v)).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, by ring⟩

theorem existsUnique_slope_of_local_additive_mobius_cover {ι : Type*} [Countable ι]
    (B : ℝ →+ ℝ) (hB : Function.Injective B) {a : ℝ} (ha : a ≠ 0) {J : Set ℝ}
    (hJ : IsOpen J) (hne : J.Nonempty) (M : ι → PGL(2, ℝ))
    (hcover : ∀ x ∈ J, ∃ i, M i • (B x : OnePoint ℝ) = (B (a * x) : OnePoint ℝ)) :
    ∃! c : ℝ, c ≠ 0 ∧ (range fun x : ℝ ↦ B (a * x) - c * B x).Countable := by
  obtain ⟨F, hF⟩ := global_projective_cover_of_local B a hJ hne M hcover
  obtain ⟨P, htranslate⟩ := exists_projectivity_with_translates_in_cover B hB a F hF
  obtain ⟨c, b, hline⟩ := affine_of_fixing_infty (fixes_infty_of_countable_translates
    B hB a F P htranslate)
  have hc := countable_error_of_affine_translates B a F P c b hline htranslate
  have hnonzero : c ≠ 0 := by
    rintro rfl
    apply not_countable_range_of_real_injection (hB.comp (mul_right_injective₀ ha))
    simpa only [Function.comp_def, zero_mul, sub_zero] using hc
  exact ⟨c, ⟨hnonzero, hc⟩, fun d hd ↦ eq_of_countable_slope_errors B hB a hd.2 hc⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
