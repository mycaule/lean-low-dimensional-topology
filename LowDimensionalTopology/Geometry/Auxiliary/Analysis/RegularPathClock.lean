/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.RegularArcVariation
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticInvariantLengthClock

/-! The Euclidean length clock of a simple lifted path, with no regularity
of its initial parametrization beyond continuity and rectifiability. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace LowDimensionalTopology.Geometry.Auxiliary.RegularArc

open scoped UpperHalfPlane

/-- Reparametrization by an increasing homeomorphism gives bounded speed
and exact variation proportional to time. -/
theorem normalized_clock_of_injOn {a b : ℍ} (L : Path a b) (hinj : InjOn L (Ico 0 1))
    (hBV : BoundedVariationOn (fun u : ℝ => (L.extend u : ℂ)) (Icc 0 1)) :
    ∃ (e : unitInterval ≃ₜ unitInterval) (_ : StrictMono e)
      (h0 : e 0 = 0) (h1 : e 1 = 1) (l : ℝ), 0 < l ∧
      let d := fun u : ℝ => ((L.reparam e e.continuous h0 h1).extend u : ℂ)
      LipschitzOnWith l.toNNReal d (Icc 0 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, variationOnFromTo d (Icc 0 1) 0 u = l * u := by
  let f : ℝ → ℂ := fun u => L.extend u
  let J : Set ℝ := Icc 0 1
  have h0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  let T := variationOnFromTo f J 0
  have hT0 : T 0 = 0 := variationOnFromTo.self _ _ _
  have hTc : ContinuousOn T J := fun x hx =>
    (hBV.continuousWithinAt_variationOnFromTo_iff h0 hx).mpr
      ((UpperHalfPlane.continuous_coe.comp L.continuous_extend).continuousWithinAt)
  have hmono : MonotoneOn T J := variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn h0
  have hT : StrictMonoOn T J := by
    intro x hx y hy hxy
    refine (hmono hx hy hxy.le).lt_of_ne ?_
    intro he
    obtain ⟨z, hxz, hzy⟩ := exists_between hxy
    have hz : z ∈ J := ⟨hx.1.trans hxz.le, hzy.le.trans hy.2⟩
    have he' : T x = T z := le_antisymm (hmono hx hz hxz.le) ((hmono hz hy hzy.le).trans_eq he.symm)
    have hd : dist (f x) (f z) ≤ dist (T x) (T z) := dist_le_dist_variationOnFromTo hBV h0 hx hz
    rw [he', dist_self] at hd
    have h : L.extend x = L.extend z := UpperHalfPlane.coe_injective (dist_le_zero.mp hd)
    rw [L.extend_apply hx, L.extend_apply hz] at h
    exact hxz.ne (congrArg Subtype.val (hinj ⟨bot_le, hxy.trans_le hy.2⟩
      ⟨bot_le, hzy.trans_le hy.2⟩ h))
  let l := T 1
  have hl : 0 < l := hT0 ▸ hT h0 h1 zero_lt_one
  let σ : unitInterval → unitInterval := fun t =>
    ⟨T t / l, div_nonneg (hT0 ▸ hT.monotoneOn h0 t.property t.property.1) hl.le,
      (div_le_one hl).mpr (hT.monotoneOn t.property h1 t.property.2)⟩
  have hσ0 : σ 0 = 0 := Subtype.ext (show T 0 / l = 0 by rw [hT0, zero_div])
  have hσ1 : σ 1 = 1 := Subtype.ext (div_self hl.ne')
  have hσ : StrictMono σ := fun x y h => div_lt_div_of_pos_right (hT x.property y.property h) hl
  have hc : Continuous σ := (hTc.domRestrict.div_const l).subtype_mk _
  have hs : Function.Surjective σ := by
    intro y
    exact intermediate_value_univ 0 1 hc (by rw [hσ0, hσ1]; exact ⟨bot_le, le_top⟩)
  let E := StrictMono.orderIsoOfSurjective σ hσ hs
  let e := E.symm.toHomeomorph
  have he0 : e 0 = 0 := E.symm.map_bot
  have he1 : e 1 = 1 := E.symm.map_top
  let d := fun u : ℝ => ((L.reparam e e.continuous he0 he1).extend u : ℂ)
  let r : ℝ → ℝ := fun u => e (projIcc 0 1 zero_le_one u)
  have hr0 : r 0 = 0 := by simp [r, he0]
  have hr (u : ℝ) (hu : u ∈ J) : r u = (e ⟨u, hu⟩ : ℝ) := by
    simp only [r, projIcc_of_mem _ hu]
  have hrm : MonotoneOn r J := by
    intro x hx y hy hxy
    rw [hr x hx, hr y hy]
    exact E.symm.monotone (show (⟨x, hx⟩ : unitInterval) ≤ ⟨y, hy⟩ from hxy)
  have hrc : Continuous r :=
    continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)
  have hmem (u : ℝ) : r u ∈ J := (e _).property
  have hde : EqOn d (f ∘ r) J := by
    intro u hu
    dsimp only [d, Function.comp_apply, f]
    rw [Path.extend_apply _ hu, Path.extend_apply _ (hmem u)]
    exact congrArg (fun t => (L t : ℂ)) (Subtype.ext (hr _ hu).symm)
  have hTval (u : ℝ) (hu : u ∈ J) : T (r u) = l * u := by
    rw [hr u hu, mul_comm]
    apply (div_eq_iff hl.ne').mp
    exact congrArg Subtype.val (E.apply_symm_apply ⟨u, hu⟩)
  refine ⟨e, E.symm.strictMono, he0, he1, l, hl, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (d x) (d y) ≤ _
    rw [show d x = f (r x) from hde hx, show d y = f (r y) from hde hy]
    refine (dist_le_dist_variationOnFromTo hBV h0 (hmem x) (hmem y)).trans ?_
    change dist (T (r x)) (T (r y)) ≤ _
    rw [hTval x hx, hTval y hy, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos hl, Real.coe_toNNReal _ hl.le]
  · intro u hu
    have hsub : Icc 0 u ⊆ J := Icc_subset_Icc le_rfl hu.2
    have hsub' : Icc 0 (r u) ⊆ J := Icc_subset_Icc le_rfl (hmem u).2
    rw [← hTval u hu]
    change variationOnFromTo d J 0 u = variationOnFromTo f J 0 (r u)
    rw [variationOnFromTo.eq_of_le _ _ hu.1, variationOnFromTo.eq_of_le _ _ (hmem u).1,
      inter_eq_self_of_subset_right hsub, inter_eq_self_of_subset_right hsub',
      variation_eq hu.1 (hde.mono hsub) hrc.continuousOn (hrm.mono hsub), hr0]

theorem normalized_clock {a b : ℍ} (L : Path a b) (hinj : Function.Injective L)
    (hBV : BoundedVariationOn (fun u : ℝ => (L.extend u : ℂ)) (Icc 0 1)) :
    ∃ (e : unitInterval ≃ₜ unitInterval) (_ : StrictMono e)
      (h0 : e 0 = 0) (h1 : e 1 = 1) (l : ℝ), 0 < l ∧
      let d := fun u : ℝ => ((L.reparam e e.continuous h0 h1).extend u : ℂ)
      LipschitzOnWith l.toNNReal d (Icc 0 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, variationOnFromTo d (Icc 0 1) 0 u = l * u :=
  normalized_clock_of_injOn L hinj.injOn hBV

end LowDimensionalTopology.Geometry.Auxiliary.RegularArc
