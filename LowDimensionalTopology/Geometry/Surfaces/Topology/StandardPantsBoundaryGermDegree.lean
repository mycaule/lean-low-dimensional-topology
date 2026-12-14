/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardPantsBoundaryAffine
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveCircleCayleyGerm
public import Mathlib.Analysis.Complex.ReImTopology

/-! Positive degree for the actual same-label standard pants boundary
square of a positive ambient partial homeomorphism preserving the physical
pants side near its actual clock anchor. The affine and Cayley coordinate
changes, and both strict sides, are proved internally.

The existing circle degree API is the vendored adaptation of
`google-deepmind/formal-papers`, `PaperLib.Topology.Circle.MapDegree`, whose
original topological references are Hatcher, *Algebraic Topology* (2002),
and Munkres, *Topology* (2000). No new external source is copied here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology CategoryTheory

namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

private theorem opposite_halfplane_positive
    {U : Set ℂ} (f : C(U, ℂ)) (hf : IsOpenEmbedding f)
    (hside : ∀ z : U, (f z).re < 0 ↔ z.val.re < 0) :
    ∀ z : U, 0 < z.val.re → 0 < (f z).re := by
  let V : Set U := {z | 0 < z.val.re}
  have hV : IsOpen V := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have him : IsOpen (f '' V) := hf.isOpenMap V hV
  have hsub : f '' V ⊆ {w : ℂ | 0 ≤ w.re} := by
    rintro w ⟨z, hz, rfl⟩
    exact le_of_not_gt (fun hn => (not_lt_of_gt hz) ((hside z).mp hn))
  intro z hz
  have hm := interior_maximal hsub him (mem_image_of_mem f hz)
  simpa only [Complex.interior_setOfPred_le_re, mem_ofPred_eq] using hm

private theorem opposite_halfplane_negative
    {U : Set ℂ} (f : C(U, ℂ)) (hf : IsOpenEmbedding f)
    (hside : ∀ z : U, 0 < (f z).re ↔ 0 < z.val.re) :
    ∀ z : U, z.val.re < 0 → (f z).re < 0 := by
  let V : Set U := {z | z.val.re < 0}
  have hV : IsOpen V := isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have him : IsOpen (f '' V) := hf.isOpenMap V hV
  have hsub : f '' V ⊆ {w : ℂ | w.re ≤ 0} := by
    rintro w ⟨z, hz, rfl⟩
    exact le_of_not_gt (fun hn => (not_lt_of_gt hz) ((hside z).mp hn))
  intro z hz
  have hm := interior_maximal hsub him (mem_image_of_mem f hz)
  simpa only [Complex.interior_setOfPred_re_le, mem_ofPred_eq] using hm

private theorem partial_positive_at_equal_point
    (e : OpenPartialHomeomorph ℂ ℂ) (x y : ℂ) (hxy : x = y)
    (hx : x ∈ e.source) (hy : y ∈ e.source)
    (hp : partialHomeomorphLocalOrientationEquiv e y hy
      (complexStandardLocalOrientation y) = complexStandardLocalOrientation (e y)) :
    partialHomeomorphLocalOrientationEquiv e x hx
      (complexStandardLocalOrientation x) = complexStandardLocalOrientation (e x) := by
  subst y
  exact hp

set_option backward.isDefEq.respectTransparency false in
private theorem positive_partial_sheet_localHomology
    (e : OpenPartialHomeomorph ℂ ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hsub : U ⊆ e.source) (hzero : (0 : ℂ) ∈ U)
    (hf : IsOpenEmbedding (fun z : U => e z.val)) (y : ℂ) (hezero : e 0 = y)
    (hor : partialHomeomorphLocalOrientationEquiv e 0 (hsub hzero)
      (complexStandardLocalOrientation 0) = complexStandardLocalOrientation (e 0)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      ⟨fun z : U => e z.val, hf.continuous⟩
      (S := {⟨0, hzero⟩}) (T := {y})
      (fun _z hz => hf.injective (hz.trans hezero.symm)) 2
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
        (complexStandardLocalOrientation 0)).val = (complexStandardLocalOrientation y).val := by
  subst y
  have hh := partialHomeomorphLocalOrientationEquiv_sheet e Subtype.val
    hU.isOpenEmbedding_subtypeVal (fun z : U => hsub z.property) ⟨0, hzero⟩
    ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
      (complexStandardLocalOrientation 0))
  simp only [Equiv.apply_symm_apply] at hh
  have hp : hf.localOrientationEquiv ⟨0, hzero⟩ 2
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
        (complexStandardLocalOrientation 0)) = complexStandardLocalOrientation (e 0) :=
    hh.symm.trans hor
  have hv := congrArg Subtype.val hp
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom] at hv
  exact hv

@[simp] private theorem cayley_symm_zero : unitCircleCayleyChart.symm (0 : ℂ) = 1 := by simp

private theorem exists_open_partial_sheet
    (e : OpenPartialHomeomorph ℂ ℂ) (hzero : (0 : ℂ) ∈ e.source)
    (P : ℂ → Prop) (hP : ∀ᶠ z : ℂ in 𝓝 0, P z) :
    ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ U ⊆ e.source ∧ ∀ z ∈ U, P z := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hzero) hP)
  exact ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun _z hz => (hb hz).1, fun _z hz => (hb hz).2⟩

private theorem partial_sheet_isOpenEmbedding
    (e : OpenPartialHomeomorph ℂ ℂ) {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ e.source) :
    IsOpenEmbedding (fun z : U => e z.val) := by
  let j : C(U, e.source) := ContinuousMap.inclusion hsub
  have hj : IsOpenEmbedding j := IsOpenEmbedding.inclusion hsub (hU.preimage continuous_subtype_val)
  exact e.isOpenEmbedding_restrict.comp hj

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem unit_circle_degree_of_positive_partial_germ
    (i : Fin 3) (F : OpenPartialHomeomorph ℂ ℂ) (h : Circle ≃ₜ Circle)
    (hsource : (1 : ℂ) ∈ F.source)
    (hcircle : ∀ᶠ v : Circle in 𝓝 1, F (v : ℂ) = (h v : ℂ))
    (hside : ∀ᶠ z : ℂ in 𝓝 1,
      (if i = 0 then ‖F z‖ < 1 else 1 < ‖F z‖) ↔
        if i = 0 then ‖z‖ < 1 else 1 < ‖z‖)
    (hor : partialHomeomorphLocalOrientationEquiv F 1 hsource
      (complexStandardLocalOrientation 1) = complexStandardLocalOrientation (F 1)) :
    Homeomorph.circleOrientationHom h = 1 := by
  let a : ℂ := (((h 1)⁻¹ : Circle) : ℂ)
  have ha : a ≠ 0 := Circle.coe_ne_zero _
  have hanorm : ‖a‖ = 1 := ((h 1)⁻¹).norm_coe
  let R := (Homeomorph.mulLeft₀ a ha).toOpenPartialHomeomorph
  let E := unitCircleCayleyChart.symm.trans (F.trans (R.trans unitCircleCayleyChart))
  have hFone : F 1 = (h 1 : ℂ) := hcircle.self_of_nhds
  have harot : a * F 1 = 1 := by
    rw [hFone]
    change (((h 1)⁻¹ * h 1 : Circle) : ℂ) = 1
    simp
  have hzero : (0 : ℂ) ∈ E.source := by
    change (0 : ℂ) ≠ 1 ∧
      unitCircleCayleyChart.symm 0 ∈ F.source ∧
        F (unitCircleCayleyChart.symm 0) ∈ R.source ∧
          a * F (unitCircleCayleyChart.symm 0) ∈ unitCircleCayleyChart.source
    rw [cayley_symm_zero, harot]
    exact ⟨by norm_num, hsource, mem_univ _, unitCircleCayleyChart_one_mem⟩
  have hEzero : E 0 = 0 := by
    change unitCircleCayleyChart (a * F (unitCircleCayleyChart.symm 0)) = 0
    rw [cayley_symm_zero, harot, unitCircleCayleyChart_one]
  have hsourceF : unitCircleCayleyChart.symm (0 : ℂ) ∈ F.source :=
    cayley_symm_zero.symm ▸ hsource
  have hFor : partialHomeomorphLocalOrientationEquiv F (unitCircleCayleyChart.symm 0) hsourceF
      (complexStandardLocalOrientation (unitCircleCayleyChart.symm 0)) =
      complexStandardLocalOrientation (F (unitCircleCayleyChart.symm 0)) := by
    exact partial_positive_at_equal_point F _ 1 cayley_symm_zero hsourceF hsource hor
  have hEor : partialHomeomorphLocalOrientationEquiv E 0 hzero
      (complexStandardLocalOrientation 0) = complexStandardLocalOrientation (E 0) :=
    cayleyNormalizedPartialChange_localOrientation F a ha 0 hzero hFor
  have hCzero : (0 : ℂ) ∈ unitCircleCayleyChart.target := by change (0 : ℂ) ≠ 1; norm_num
  have hinv : Tendsto unitCircleCayleyChart.symm (𝓝 0) (𝓝 (1 : ℂ)) := by
    simpa only [cayley_symm_zero] using (unitCircleCayleyChart.symm.continuousAt hCzero).tendsto
  have hhalf : ∀ᶠ z : ℂ in 𝓝 0,
      (if i = 0 then (E z).re < 0 else 0 < (E z).re) ↔
        if i = 0 then z.re < 0 else 0 < z.re := by
    filter_upwards [E.open_source.mem_nhds hzero, hinv.eventually hside] with z hz hs
    have hsout : a * F (unitCircleCayleyChart.symm z) ∈ unitCircleCayleyChart.source := hz.2.2.2
    have hsin : unitCircleCayleyChart.symm z ∈ unitCircleCayleyChart.source :=
      unitCircleCayleyChart.map_target hz.1
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hs ⊢
      have hleft := unitCircleCayleyChart_re_neg_iff _ hsout
      have hright := unitCircleCayleyChart_re_neg_iff _ hsin
      rw [unitCircleCayleyChart.right_inv hz.1] at hright
      rw [norm_mul, hanorm, one_mul] at hleft
      exact hleft.trans (hs.trans hright.symm)
    · simp only [hi, ↓reduceIte] at hs ⊢
      have hleft := unitCircleCayleyChart_re_pos_iff _ hsout
      have hright := unitCircleCayleyChart_re_pos_iff _ hsin
      rw [unitCircleCayleyChart.right_inv hz.1] at hright
      rw [norm_mul, hanorm, one_mul] at hleft
      exact hleft.trans (hs.trans hright.symm)
  obtain ⟨U, hU, hzU, hUE, hhalfU⟩ := exists_open_partial_sheet E hzero _ hhalf
  have hf : IsOpenEmbedding (fun z : U => E z.val) := partial_sheet_isOpenEmbedding E hU hUE
  let f : C(U, ℂ) := ⟨fun z => E z.val, hf.continuous⟩
  have hfzero : f ⟨0, hzU⟩ = 0 := hEzero
  have hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re := by
    by_cases hi : i = 0
    · apply opposite_halfplane_positive f hf
      intro z
      change (E z.val).re < 0 ↔ z.val.re < 0
      simpa only [hi, ↓reduceIte] using hhalfU z.val z.property
    · intro z hz
      have hs := hhalfU z.val z.property
      simp only [hi, ↓reduceIte] at hs
      exact hs.mpr hz
  have hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0 := by
    by_cases hi : i = 0
    · intro z hz
      have hs := hhalfU z.val z.property
      simp only [hi, ↓reduceIte] at hs
      exact hs.mpr hz
    · apply opposite_halfplane_negative f hf
      intro z
      change 0 < (E z.val).re ↔ 0 < z.val.re
      simpa only [hi, ↓reduceIte] using hhalfU z.val z.property
  apply circleOrientation_eq_one_of_positive_cayley_germ F h hcircle hU hzU f
    (fun _z => rfl) hf hfzero hpos hneg
  exact positive_partial_sheet_localHomology E hU hUE hzU hf 0 hEzero hEor

set_option backward.isDefEq.respectTransparency false in
/-- A positive actual ambient partial homeomorphism preserving the
physical standard-pants side near the original clock anchor induces
degree one on that same labelled original boundary circle. -/
theorem pantsBoundary_circleOrientation_eq_one_of_positive_germ
    (i : Fin 3) (F : OpenPartialHomeomorph ℂ ℂ) (h : Circle ≃ₜ Circle)
    (hsource : (pantsBoundaryClock i 1).val ∈ F.source)
    (hcircle : ∀ᶠ v : Circle in 𝓝 1,
      F (pantsBoundaryClock i v).val = (pantsBoundaryClock i (h v)).val)
    (hside : ∀ᶠ z : ℂ in 𝓝 (pantsBoundaryClock i 1).val,
      F z ∈ pantsPlanarRegion ↔ z ∈ pantsPlanarRegion)
    (hor : partialHomeomorphLocalOrientationEquiv F (pantsBoundaryClock i 1).val hsource
      (complexStandardLocalOrientation (pantsBoundaryClock i 1).val) =
        complexStandardLocalOrientation (F (pantsBoundaryClock i 1).val)) :
    Homeomorph.circleOrientationHom h = 1 := by
  let A := pantsBoundaryAffine i
  let E := A.toOpenPartialHomeomorph.trans (F.trans A.symm.toOpenPartialHomeomorph)
  have hAone : A 1 = (pantsBoundaryClock i 1).val := by
    simpa only [Circle.coe_one] using pantsBoundaryAffine_circle i 1
  have hsourceE : (1 : ℂ) ∈ E.source := by
    change (1 : ℂ) ∈ (univ : Set ℂ) ∧ A 1 ∈ F.source ∧ F (A 1) ∈ (univ : Set ℂ)
    exact ⟨mem_univ _, hAone.symm ▸ hsource, mem_univ _⟩
  have hcircleE : ∀ᶠ v : Circle in 𝓝 1, E (v : ℂ) = (h v : ℂ) := by
    filter_upwards [hcircle] with v hv
    change A.symm (F (A (v : ℂ))) = (h v : ℂ)
    rw [pantsBoundaryAffine_circle, hv, ← pantsBoundaryAffine_circle]
    exact A.symm_apply_apply _
  have hEone : E 1 = (h 1 : ℂ) := hcircleE.self_of_nhds
  have hEor : partialHomeomorphLocalOrientationEquiv E 1 hsourceE
      (complexStandardLocalOrientation 1) = complexStandardLocalOrientation (E 1) := by
    rw [partialHomeomorphLocalOrientationEquiv_trans, pantsBoundaryAffine_localOrientation,
      partialHomeomorphLocalOrientationEquiv_trans]
    have hsourceF : A 1 ∈ F.source := hAone.symm ▸ hsource
    have hF : partialHomeomorphLocalOrientationEquiv F (A 1) hsourceF
        (complexStandardLocalOrientation (A 1)) = complexStandardLocalOrientation (F (A 1)) := by
      exact partial_positive_at_equal_point F _ _ hAone hsourceF hsource hor
    change partialHomeomorphLocalOrientationEquiv A.symm.toOpenPartialHomeomorph (F (A 1)) _
      (partialHomeomorphLocalOrientationEquiv F (A 1) hsourceF
        (complexStandardLocalOrientation (A 1))) =
      complexStandardLocalOrientation (A.symm (F (A 1)))
    rw [hF, pantsBoundaryAffine_symm_localOrientation]
  have hphysical : ∀ᶠ z : ℂ in 𝓝 1,
      F (A z) ∈ pantsPlanarRegion ↔ A z ∈ pantsPlanarRegion := by
    have hh : Tendsto A (𝓝 1) (𝓝 (pantsBoundaryClock i 1).val) := by
      rw [← hAone]
      exact A.continuous.continuousAt.tendsto
    exact hh.eventually hside
  have hinput : ∀ᶠ z : ℂ in 𝓝 1,
      A z ∈ pantsPlanarRegion ↔ if i = 0 then ‖z‖ < 1 else 1 < ‖z‖ := by
    simpa only [Circle.coe_one] using pantsBoundaryAffine_pants_side_germ i 1
  have houtput : ∀ᶠ z : ℂ in 𝓝 1,
      A (E z) ∈ pantsPlanarRegion ↔ if i = 0 then ‖E z‖ < 1 else 1 < ‖E z‖ := by
    have hh : Tendsto E (𝓝 1) (𝓝 (h 1 : ℂ)) := by
      simpa only [hEone] using (E.continuousAt hsourceE).tendsto
    exact hh.eventually (pantsBoundaryAffine_pants_side_germ i (h 1))
  apply unit_circle_degree_of_positive_partial_germ i E h hsourceE hcircleE _ hEor
  filter_upwards [hphysical, hinput, houtput] with z hp hi ho
  have he : A (E z) = F (A z) := A.apply_symm_apply _
  rw [he] at ho
  exact ho.symm.trans (hp.trans hi)

end LowDimensionalTopology.Geometry.Surfaces
