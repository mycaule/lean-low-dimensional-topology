/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ComplexHomologicalOrientation
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import Mathlib.Topology.Homotopy.Affine
public import LowDimensionalTopology.External.PaperLib.Topology.Circle.MapDegree

/-! A local, actual homological boundary-orientation argument. The full
zero-avoiding affine homotopy identifies the map with conjugation on local
homology. Positive local homology therefore forces degree one for a given
circle clock satisfying the same actual centered coordinate equation.
This module does not assume that an arbitrary closed-core homeomorphism
extends outside its core; the actual ambient comparison must supply the
open-domain map used here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Preserving the two real half-planes and reversing their common
axis keeps the complete affine homotopy to conjugation away from zero. -/
theorem affine_conj_ne_zero_of_halfplane_axis_signs
    {U : Set ℂ} (f : C(U, ℂ))
    (hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re)
    (hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0)
    (hup : ∀ z : U, z.val.re = 0 → 0 < z.val.im → (f z).im < 0)
    (hdown : ∀ z : U, z.val.re = 0 → z.val.im < 0 → 0 < (f z).im)
    (s : I) (z : U) (hz : z.val ≠ 0) :
    (1 - (s : ℝ)) • f z + (s : ℝ) • conj z.val ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.add_re, Complex.smul_re, Complex.conj_re, Complex.zero_re,
    smul_eq_mul] at hre
  simp only [Complex.add_im, Complex.smul_im, Complex.conj_im, Complex.zero_im,
    smul_eq_mul] at him
  have ha : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  have hb : 0 ≤ (s : ℝ) := s.property.1
  have hab : (1 - (s : ℝ)) + (s : ℝ) = 1 := sub_add_cancel 1 _
  rcases lt_trichotomy z.val.re 0 with hn | hzero | hp
  · have hh := (convex_Iio (𝕜 := ℝ) (0 : ℝ)) (hneg z hn) hn ha hb hab
    change (1 - (s : ℝ)) * (f z).re + (s : ℝ) * z.val.re < 0 at hh
    rw [hre] at hh
    exact (lt_irrefl _ hh)
  · have hne : z.val.im ≠ 0 := by
      intro hi
      exact hz (Complex.ext hzero hi)
    rcases lt_or_gt_of_ne hne with hi | hi
    · have hh := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (hdown z hzero hi) (neg_pos.mpr hi) ha hb hab
      change 0 < (1 - (s : ℝ)) * (f z).im + (s : ℝ) * -z.val.im at hh
      rw [him] at hh
      exact (lt_irrefl _ hh)
    · have hh := (convex_Iio (𝕜 := ℝ) (0 : ℝ)) (hup z hzero hi) (neg_neg_of_pos hi) ha hb hab
      change (1 - (s : ℝ)) * (f z).im + (s : ℝ) * -z.val.im < 0 at hh
      rw [him] at hh
      exact (lt_irrefl _ hh)
  · have hh := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (hpos z hp) hp ha hb hab
    change 0 < (1 - (s : ℝ)) * (f z).re + (s : ℝ) * z.val.re at hh
    rw [hre] at hh
    exact (lt_irrefl _ hh)

open TauCeti CategoryTheory

theorem halfplane_axis_fiber_subset
    {U : Set ℂ} (hzero : (0 : ℂ) ∈ U) (f : C(U, ℂ))
    (hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re)
    (hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0)
    (hup : ∀ z : U, z.val.re = 0 → 0 < z.val.im → (f z).im < 0)
    (hdown : ∀ z : U, z.val.re = 0 → z.val.im < 0 → 0 < (f z).im) :
    f ⁻¹' {0} ⊆ {⟨0, hzero⟩} := by
  intro z hz
  apply Subtype.ext
  by_contra hne
  have hh := affine_conj_ne_zero_of_halfplane_axis_signs f hpos hneg hup hdown 0 z hne
  apply hh
  simpa using hz

def conjugationOnOpen (U : Set ℂ) : C(U, ℂ) :=
  ⟨fun z => conj z.val, Complex.continuous_conj.comp continuous_subtype_val⟩

theorem conjugationOnOpen_fiber_subset
    {U : Set ℂ} (hzero : (0 : ℂ) ∈ U) :
    conjugationOnOpen U ⁻¹' {0} ⊆ {⟨0, hzero⟩} := by
  intro z hz
  apply Subtype.ext
  change conj z.val = 0 at hz
  simpa only [map_zero, Complex.conj_conj] using congrArg conj hz

/-- The actual affine homotopy proves equality of the entire local
homology map with complex conjugation, in every degree. -/
theorem halfplane_axis_localHomologyMap_eq_conj
    {U : Set ℂ} (hzero : (0 : ℂ) ∈ U) (f : C(U, ℂ))
    (hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re)
    (hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0)
    (hup : ∀ z : U, z.val.re = 0 → 0 < z.val.im → (f z).im < 0)
    (hdown : ∀ z : U, z.val.re = 0 → z.val.im < 0 → 0 < (f z).im)
    (k : ℕ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
        (halfplane_axis_fiber_subset hzero f hpos hneg hup hdown) k =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (conjugationOnOpen U)
        (conjugationOnOpen_fiber_subset hzero) k := by
  apply localHomologyMap_eq_of_homotopy _ (ContinuousMap.Homotopy.affine f (conjugationOnOpen U))
  intro s z hz
  have hne : z.val ≠ 0 := fun he => hz (Subtype.ext he)
  change (ContinuousMap.Homotopy.affine f (conjugationOnOpen U)) (s, z) ≠ 0
  rw [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module]
  exact affine_conj_ne_zero_of_halfplane_axis_signs f hpos hneg hup hdown s z hne

def complexStandardLocalOrientation (z : ℂ) : LocalOrientation ℂ z 2 :=
  (OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart (mem_univ z)
    Complex.basisOneI.orientation Complex.finrank_real_complex

set_option backward.isDefEq.respectTransparency false in
/-- Axis reversal sends the actual standard local generator to its
negative. This uses the full actual map, not a differentiability premise. -/
theorem halfplane_axis_localHomology_negative
    {U : Set ℂ} (hU : IsOpen U) (hzero : (0 : ℂ) ∈ U) (f : C(U, ℂ))
    (hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re)
    (hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0)
    (hup : ∀ z : U, z.val.re = 0 → 0 < z.val.im → (f z).im < 0)
    (hdown : ∀ z : U, z.val.re = 0 → z.val.im < 0 → 0 < (f z).im) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
        (halfplane_axis_fiber_subset hzero f hpos hneg hup hdown) 2
        ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
          (complexStandardLocalOrientation 0)).val = -(complexStandardLocalOrientation 0).val := by
  rw [halfplane_axis_localHomologyMap_eq_conj hzero f hpos hneg hup hdown 2]
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hdet : L.det = -1 := by
    change LinearMap.det Complex.conjAe.toLinearEquiv.toLinearMap = -1
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Complex.toMatrix_conjAe]
    norm_num [Matrix.det_fin_two]
  have hLpre : (L : C(ℂ, ℂ)) ⁻¹' {0} ⊆ {0} := by
    intro z hz
    exact (L.toContinuousLinearEquivOfDetNeZero (by rw [hdet]; norm_num)).map_eq_zero_iff.mp hz
  have hLmap : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (L : C(ℂ, ℂ)) hLpre 2 =
      (-1 : ℤ) • 𝟙 _ := by
    rw [localHomologyMap_def]
    have hm := singularHomologyMap_continuousLinearMap_compl_zero
      (ModuleCat.of ℤ (ULift.{0} ℤ)) L (fun z hz hLz => hz (hLpre hLz)) 2
    simpa only [hdet, sign_neg (by norm_num : (-1 : ℝ) < 0), SignType.coe_neg_one] using hm
  let ι : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιpre : ι ⁻¹' {0} ⊆ {⟨0, hzero⟩} := fun z hz => Subtype.ext hz
  have hexc := hU.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
    ⟨0, hzero⟩ (complexStandardLocalOrientation 0) hιpre
  have heq : (L : C(ℂ, ℂ)).comp ι = conjugationOnOpen U := rfl
  have hcomp := localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) ι (L : C(ℂ, ℂ))
    hιpre hLpre 2
  have hcomp' : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ι hιpre 2 ≫
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (L : C(ℂ, ℂ)) hLpre 2 =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (conjugationOnOpen U)
        (conjugationOnOpen_fiber_subset hzero) 2 := by
    simpa only [heq] using hcomp
  have hvalue := ConcreteCategory.congr_hom hcomp'
    ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
      (complexStandardLocalOrientation 0)).val
  rw [ConcreteCategory.comp_apply, hexc, hLmap] at hvalue
  simpa using hvalue.symm

/-- Actual positive local homology excludes a reversed common axis. -/
theorem halfplane_axis_not_reversed_of_positive_localHomology
    {U : Set ℂ} (hU : IsOpen U) (hzero : (0 : ℂ) ∈ U) (f : C(U, ℂ))
    (hf : IsOpenEmbedding f) (hfzero : f ⟨0, hzero⟩ = 0)
    (hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re)
    (hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0)
    (hor : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
      (S := {⟨0, hzero⟩}) (T := {0})
      (fun _z hz => hf.injective (hz.trans hfzero.symm)) 2
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
        (complexStandardLocalOrientation 0)).val = (complexStandardLocalOrientation 0).val) :
    ¬ ((∀ z : U, z.val.re = 0 → 0 < z.val.im → (f z).im < 0) ∧
      (∀ z : U, z.val.re = 0 → z.val.im < 0 → 0 < (f z).im)) := by
  rintro ⟨hup, hdown⟩
  have hm := halfplane_axis_localHomology_negative hU hzero f hpos hneg hup hdown
  rw [hor] at hm
  have hi := singularHomologyComplSingletonFinrankIso
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (OpenPartialHomeomorph.refl ℂ) (mem_univ (0 : ℂ))
  rw [Complex.finrank_real_complex] at hi
  exact IsLocalOrientation.neg_ne hi (complexStandardLocalOrientation 0).property hm.symm

/-- In actual centered half-plane coordinates, a genuine circle boundary
clock has positive degree whenever the map preserves the actual two sides
and the standard local homological orientation. The same given lift is used
in the pointwise coordinate equation. -/
theorem circleOrientation_eq_one_of_halfplane_localHomology
    {U : Set ℂ} (hU : IsOpen U) (hzero : (0 : ℂ) ∈ U) (f : C(U, ℂ))
    (hf : IsOpenEmbedding f) (hfzero : f ⟨0, hzero⟩ = 0)
    (hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re)
    (hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0)
    (hor : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
      (S := {⟨0, hzero⟩}) (T := {0})
      (fun _z hz => hf.injective (hz.trans hfzero.symm)) 2
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
        (complexStandardLocalOrientation 0)).val = (complexStandardLocalOrientation 0).val)
    (h : Circle ≃ₜ Circle) (L : ℝ → ℝ) (hL : (h : C(Circle, Circle)).IsCircleLift L)
    (u : ℝ) (hclock : ∀ z : U, z.val.re = 0 → (f z).im = L (z.val.im + u) - L u) :
    Homeomorph.circleOrientationHom h = 1 := by
  rcases h.strictMono_or_strictAnti_of_isCircleLift hL with hm | hm
  · exact (h.circleOrientationHom_eq_one_iff_strictMono hL).2 hm
  · apply False.elim
    apply halfplane_axis_not_reversed_of_positive_localHomology hU hzero f hf hfzero hpos hneg hor
    constructor
    · intro z hz hzi
      rw [hclock z hz]
      exact sub_neg.mpr (hm (by linarith : u < z.val.im + u))
    · intro z hz hzi
      rw [hclock z hz]
      exact sub_pos.mpr (hm (by linarith : z.val.im + u < u))

end LowDimensionalTopology.Geometry.Surfaces
