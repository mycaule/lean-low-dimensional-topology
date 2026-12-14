/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.HomeomorphLocalOrientation
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Singular.LocalHomology.Derivative
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Convex

/-! An oriented topological plane homeomorphism cannot reverse the two
strict sides of an oriented imaginary axis. The proof uses a genuine
zero-avoiding affine homotopy to the reflection, whose local homology is
minus the identity. No differentiability of the homeomorphism is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology
open TauCeti

private theorem localHomologyMap_fixed_of_comap
    (o : HomologicalOrientation ℂ ℂ 2) (F : ℂ ≃ₜ ℂ) (hF0 : F 0 = 0)
    (hF : o.comap F.isOpenEmbedding = o)
    (hpre : (ContinuousMap.ofClass F) ⁻¹' {0} ⊆ {0}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass F) hpre 2
      (o 0).val = (o 0).val := by
  have hh := HomologicalOrientation.localOrientationEquiv_comap_apply o F.isOpenEmbedding 0
  rw [hF] at hh
  have hh' := congrArg Subtype.val hh
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom] at hh'
  have hc (y : ℂ) (hy : F 0 = y) :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass F)
        (S := {0}) (T := {y}) (fun z hz => F.injective (hz.trans hy.symm)) 2
        (o 0).val = (o y).val := by
    subst y
    exact hh'
  exact hc 0 hF0

/-- Reversing both strict real sides while preserving the orientation of
the imaginary axis contradicts actual homological orientation preservation. -/
theorem not_axis_side_flip_of_homologicalOrientation
    (o : HomologicalOrientation ℂ ℂ 2) (F : ℂ ≃ₜ ℂ) (hF0 : F 0 = 0)
    (hF : o.comap F.isOpenEmbedding = o)
    (hflip : ∀ z : ℂ, z.re ≠ 0 → (F z).re * z.re < 0)
    (haxis : ∀ z : ℂ, z.re = 0 → z ≠ 0 → 0 < (F z).im * z.im) : False := by
  let L : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hLdet : L.det = -1 := by
    change LinearMap.det (-(Complex.conjAe.toLinearEquiv.toLinearMap)) = -1
    rw [← LinearMap.det_toMatrix Complex.basisOneI, map_neg, Complex.toMatrix_conjAe]
    norm_num [Matrix.det_fin_two]
  have hFpre : (ContinuousMap.ofClass F) ⁻¹' {0} ⊆ {0} := by
    intro z hz
    exact F.injective (hz.trans hF0.symm)
  have hLpre : (L : C(ℂ, ℂ)) ⁻¹' {0} ⊆ {0} := by
    intro z hz
    exact (L.toContinuousLinearEquivOfDetNeZero (by rw [hLdet]; norm_num)).map_eq_zero_iff.mp hz
  let H := ContinuousMap.Homotopy.affine (ContinuousMap.ofClass F) (L : C(ℂ, ℂ))
  have hH (t : I) (z : ℂ) (hz : z ∉ ({0} : Set ℂ)) : H (t, z) ∉ ({0} : Set ℂ) := by
    intro hzero
    have hz0 : z ≠ 0 := hz
    change H (t, z) = 0 at hzero
    dsimp only [H] at hzero
    rw [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module] at hzero
    by_cases hre : z.re = 0
    · have him : z.im ≠ 0 := by
        intro him
        exact hz0 (Complex.ext hre him)
      have ha := haxis z hre hz0
      have hb : 0 < z.im * z.im := mul_self_pos.mpr him
      have hc := (convex_Ioi (0 : ℝ)).lineMap_mem ha hb t.property
      have heq : (1 - (t : ℝ)) * (F z).im + (t : ℝ) * z.im = 0 := by
        simpa [L, Complex.real_smul] using congrArg Complex.im hzero
      have hw : (1 - (t : ℝ)) * ((F z).im * z.im) + (t : ℝ) * (z.im * z.im) = 0 := by
        calc
          _ = ((1 - (t : ℝ)) * (F z).im + (t : ℝ) * z.im) * z.im := by ring
          _ = 0 := by rw [heq, zero_mul]
      change 0 < AffineMap.lineMap ((F z).im * z.im) (z.im * z.im) (t : ℝ) at hc
      rw [AffineMap.lineMap_apply_module] at hc
      exact hc.ne' hw
    · have ha := hflip z hre
      have hb : -(z.re * z.re) < 0 := neg_neg_of_pos (mul_self_pos.mpr hre)
      have hc := (convex_Iio (0 : ℝ)).lineMap_mem ha hb t.property
      have heq : (1 - (t : ℝ)) * (F z).re + (t : ℝ) * -z.re = 0 := by
        simpa [L, Complex.real_smul] using congrArg Complex.re hzero
      have hw : (1 - (t : ℝ)) * ((F z).re * z.re) + (t : ℝ) * -(z.re * z.re) = 0 := by
        calc
          _ = ((1 - (t : ℝ)) * (F z).re + (t : ℝ) * -z.re) * z.re := by ring
          _ = 0 := by rw [heq, zero_mul]
      change AffineMap.lineMap ((F z).re * z.re) (-(z.re * z.re)) (t : ℝ) < 0 at hc
      rw [AffineMap.lineMap_apply_module] at hc
      exact hc.ne hw
  have hmaps := localHomologyMap_eq_of_homotopy (ModuleCat.of ℤ (ULift.{0} ℤ)) H hH hFpre hLpre 2
  have hLmaps : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (L : C(ℂ, ℂ)) hLpre 2 =
      (-1 : ℤ) • 𝟙 _ := by
    rw [localHomologyMap_def]
    have hm := singularHomologyMap_continuousLinearMap_compl_zero
      (ModuleCat.of ℤ (ULift.{0} ℤ)) L (fun z hz hLz => hz (hLpre hLz)) 2
    simpa only [hLdet, sign_neg (by norm_num : (-1 : ℝ) < 0), SignType.coe_neg_one] using hm
  have hval := ConcreteCategory.congr_hom (hmaps.trans hLmaps) (o 0).val
  rw [localHomologyMap_fixed_of_comap o F hF0 hF hFpre] at hval
  have hneg : (o 0).val = -(o 0).val := by simpa using hval
  have hcoef : (1 : ℤ) • (o 0).val = (-1 : ℤ) • (o 0).val := by simpa using hneg
  have hbad := o.zsmul_left_injective Complex.finrank_real_complex 0 hcoef
  norm_num at hbad

/-- A topological plane homeomorphism preserving the actual homological
orientation and the oriented imaginary axis preserves both strict sides.
Its axis clock need only preserve order; no derivative is requested. -/
theorem complex_axis_sides_preserved_of_homologicalOrientation
    (o : HomologicalOrientation ℂ ℂ 2) (F : ℂ ≃ₜ ℂ) (hF0 : F 0 = 0)
    (hF : o.comap F.isOpenEmbedding = o)
    (haxis : ∀ z : ℂ, (F z).re = 0 ↔ z.re = 0)
    (hclock : ∀ z : ℂ, z.re = 0 → z ≠ 0 → 0 < (F z).im * z.im) (z : ℂ) :
    ((F z).re < 0 ↔ z.re < 0) ∧ (0 < (F z).re ↔ 0 < z.re) := by
  have hsplit (S : Set ℂ) (hS : IsPreconnected S) (hne : ∀ w ∈ S, w.re ≠ 0) :
      (∀ w ∈ S, (F w).re < 0) ∨ (∀ w ∈ S, 0 < (F w).re) := by
    have hc := hS.image F F.continuous.continuousOn
    have hs : F '' S ⊆ {w : ℂ | w.re < 0} ∪ {w : ℂ | 0 < w.re} := by
      rintro _ ⟨w, hw, rfl⟩
      exact lt_or_gt_of_ne (fun he => hne w hw ((haxis w).mp he))
    rcases hc.subset_or_subset (isOpen_lt Complex.continuous_re continuous_const)
      (isOpen_lt continuous_const Complex.continuous_re)
      (disjoint_left.mpr fun w hn hp => lt_asymm (show w.re < 0 from hn) (show 0 < w.re from hp)) hs
      with h | h
    · exact Or.inl (fun w hw => h (mem_image_of_mem F hw))
    · exact Or.inr (fun w hw => h (mem_image_of_mem F hw))
  have hp := hsplit {w : ℂ | 0 < w.re} (convex_halfSpace_re_gt 0).isPreconnected
    (fun _ hw => ne_of_gt hw)
  have hn := hsplit {w : ℂ | w.re < 0} (convex_halfSpace_re_lt 0).isPreconnected
    (fun _ hw => ne_of_lt hw)
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · obtain ⟨w, hw⟩ := F.surjective 1
    have hne : w.re ≠ 0 := by
      intro he
      have hh := (haxis w).mpr he
      rw [hw] at hh
      norm_num at hh
    rcases lt_or_gt_of_ne hne with hwneg | hwpos
    · have hh := hn w hwneg
      rw [hw] at hh
      norm_num at hh
    · have hh := hp w hwpos
      rw [hw] at hh
      norm_num at hh
  · apply False.elim
    apply not_axis_side_flip_of_homologicalOrientation o F hF0 hF _ hclock
    intro w hw
    rcases lt_or_gt_of_ne hw with hwneg | hwpos
    · exact mul_neg_of_pos_of_neg (hn w hwneg) hwneg
    · exact mul_neg_of_neg_of_pos (hp w hwpos) hwpos
  · by_cases hz : z.re = 0
    · have hfz := (haxis z).mpr hz
      simp [hfz, hz]
    · rcases lt_or_gt_of_ne hz with hzneg | hzpos
      · have hfz := hn z hzneg
        exact ⟨iff_of_true hfz hzneg, iff_of_false (not_lt.mpr hfz.le) (not_lt.mpr hzneg.le)⟩
      · have hfz := hp z hzpos
        exact ⟨iff_of_false (not_lt.mpr hfz.le) (not_lt.mpr hzpos.le), iff_of_true hfz hzpos⟩
  · obtain ⟨w, hw⟩ := F.surjective (-1)
    have hne : w.re ≠ 0 := by
      intro he
      have hh := (haxis w).mpr he
      rw [hw] at hh
      norm_num at hh
    rcases lt_or_gt_of_ne hne with hwneg | hwpos
    · have hh := hn w hwneg
      rw [hw] at hh
      norm_num at hh
    · have hh := hp w hwpos
      rw [hw] at hh
      norm_num at hh

end LowDimensionalTopology.Geometry.Auxiliary.Topology
