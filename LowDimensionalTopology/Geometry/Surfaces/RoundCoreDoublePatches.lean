/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreDouble

/-! Genuine annular coordinates on the double of a round retained core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Reflection in the unit circle, including the harmless total value at zero. -/
def circleReflection (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

@[simp] theorem circleReflection_involutive (z : ℂ) :
    circleReflection (circleReflection z) = z := by simp [circleReflection]

@[simp] theorem norm_circleReflection (z : ℂ) :
    ‖circleReflection z‖ = ‖z‖⁻¹ := by simp [circleReflection]

theorem circleReflection_eq_self {z : ℂ} (hz : ‖z‖ = 1) : circleReflection z = z := by
  simp [circleReflection, Complex.inv_def, Complex.normSq_eq_norm_sq, hz]

theorem circleReflection_continuousAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt circleReflection z :=
  (Complex.continuous_conj.continuousAt).inv₀ (by simpa using hz)

namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

/-- The compact annulus used to control both banks simultaneously. -/
def doubleClosedAnnulus (i : Fin D.count) : Set ℂ :=
  {z | (D.r i)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ D.r i}

/-- The open annulus crossing the seam. -/
def doubleAnnulus (i : Fin D.count) : Set ℂ :=
  {z | (D.r i)⁻¹ < ‖z‖ ∧ ‖z‖ < D.r i}

theorem doubleClosedAnnulus_ne_zero {i : Fin D.count} {z : ℂ}
    (hz : z ∈ D.doubleClosedAnnulus i) : z ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr (zero_lt_one.trans (D.one_lt i))).trans_le hz.1)

theorem reflection_outer_of_inner {i : Fin D.count} {z : ℂ}
    (hz : z ∈ D.doubleClosedAnnulus i) (hinner : ‖z‖ ≤ 1) :
    1 ≤ ‖circleReflection z‖ ∧ ‖circleReflection z‖ ≤ D.r i := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (D.doubleClosedAnnulus_ne_zero hz)
  rw [norm_circleReflection]
  constructor
  · simpa using (inv_le_inv₀ zero_lt_one hn).mpr hinner
  · simpa using (inv_le_inv₀ hn (inv_pos.mpr (zero_lt_one.trans (D.one_lt i)))).mpr hz.1

/-- On the first bank use the old coordinate; on the other use circle reflection. -/
def doublePatch (i : Fin D.count) (z : ℂ) : D.Double :=
  if h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ D.r i then
    D.positive ⟨D.e i z, (D.side i z (D.band i z h.1 h.2)).mpr h.1⟩
  else if h : 1 ≤ ‖circleReflection z‖ ∧ ‖circleReflection z‖ ≤ D.r i then
    D.negative ⟨D.e i (circleReflection z),
      (D.side i _ (D.band i _ h.1 h.2)).mpr h.1⟩
  else D.positive (D.seam (i, 1))

theorem doublePatch_outer (i : Fin D.count) {z : ℂ}
    (hz : 1 ≤ ‖z‖) (hr : ‖z‖ ≤ D.r i) :
    D.doublePatch i z = D.positive ⟨D.e i z,
      (D.side i z (D.band i z hz hr)).mpr hz⟩ := by
  rw [doublePatch, dite_eq_left ⟨hz, hr⟩]

theorem doublePatch_inner (i : Fin D.count) {z : ℂ}
    (hz : 1 ≤ ‖circleReflection z‖) (hr : ‖circleReflection z‖ ≤ D.r i) :
    D.doublePatch i z = D.negative ⟨D.e i (circleReflection z),
      (D.side i _ (D.band i _ hz hr)).mpr hz⟩ := by
  by_cases ho : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ D.r i
  · have hn : 0 < ‖z‖ := zero_lt_one.trans_le ho.1
    have hle : ‖z‖ ≤ 1 := by
      rw [norm_circleReflection] at hz
      simpa using (inv_le_inv₀ zero_lt_one hn).mp (by simpa using hz)
    have heq := le_antisymm hle ho.1
    let w : Circle := ⟨z, show z ∈ Metric.sphere (0 : ℂ) 1 by simpa using heq⟩
    rw [D.doublePatch_outer i ho.1 ho.2]
    exact (D.positive_seam (i, w)).trans (congrArg D.negative
      (Subtype.ext (congrArg (D.e i) (circleReflection_eq_self heq).symm)))
  · rw [doublePatch, dite_eq_right ho, dite_eq_left ⟨hz, hr⟩]

theorem doublePatch_eq_positive_iff (i : Fin D.count) {z : ℂ}
    (hr : z ∈ D.doubleClosedAnnulus i) (x : K) :
    D.doublePatch i z = D.positive x ↔ 1 ≤ ‖z‖ ∧ D.e i z = x.val := by
  by_cases ho : 1 ≤ ‖z‖
  · rw [D.doublePatch_outer i ho hr.2, D.positive_injective.eq_iff, Subtype.ext_iff]
    exact iff_and_self.mpr (fun _ => ho)
  · have hinner := D.reflection_outer_of_inner hr (not_le.mp ho).le
    rw [D.doublePatch_inner i hinner.1 hinner.2, eq_comm, D.positive_eq_negative_iff]
    refine iff_of_false ?_ (fun h => ho h.1)
    rintro ⟨⟨j, w⟩, _, he⟩
    have he' : D.e j w = D.e i (circleReflection z) := congrArg Subtype.val he
    have hji : j = i := by
      by_contra hn
      exact disjoint_left.mp (D.disjoint hn)
        ((D.e j).map_source (D.circle_mem_source j w))
        (he'.symm ▸ (D.e i).map_source (D.band i _ hinner.1 hinner.2))
    subst j
    have hez := (D.e i).injOn (D.circle_mem_source i w)
      (D.band i _ hinner.1 hinner.2) he'
    have heqn : ‖circleReflection z‖ = 1 := by rw [← hez]; simp
    have heqr : ‖z‖ = 1 := by
      have := congrArg (fun a : ℂ => ‖circleReflection a‖) hez
      simpa using this.symm
    exact ho heqr.ge

theorem doublePatch_eq_negative_iff (i : Fin D.count) {z : ℂ}
    (hr : z ∈ D.doubleClosedAnnulus i) (x : K) :
    D.doublePatch i z = D.negative x ↔
      1 ≤ ‖circleReflection z‖ ∧ D.e i (circleReflection z) = x.val := by
  by_cases hi : ‖z‖ ≤ 1
  · have h := D.reflection_outer_of_inner hr hi
    rw [D.doublePatch_inner i h.1 h.2, D.negative_injective.eq_iff, Subtype.ext_iff]
    exact iff_and_self.mpr (fun _ => h.1)
  · have ho : 1 < ‖z‖ := not_le.mp hi
    rw [D.doublePatch_outer i ho.le hr.2, D.positive_eq_negative_iff]
    refine iff_of_false ?_ ?_
    · rintro ⟨⟨j, w⟩, he, _⟩
      have he' : D.e j w = D.e i z := congrArg Subtype.val he
      have hji : j = i := by
        by_contra hn
        exact disjoint_left.mp (D.disjoint hn)
          ((D.e j).map_source (D.circle_mem_source j w))
          (he'.symm ▸ (D.e i).map_source (D.band i z ho.le hr.2))
      subst j
      have hez := (D.e i).injOn (D.circle_mem_source i w) (D.band i z ho.le hr.2) he'
      have : ‖z‖ = 1 := by rw [← hez]; simp
      exact ho.ne' this
    · rintro ⟨h, _⟩
      rw [norm_circleReflection] at h
      have : ‖z‖ ≤ 1 := by simpa using
        (inv_le_inv₀ zero_lt_one (zero_lt_one.trans ho)).mp (by simpa using h)
      exact hi this

theorem doublePatch_injOn (i : Fin D.count) : InjOn (D.doublePatch i) (D.doubleClosedAnnulus i) := by
  intro z hz w hw he
  have hc : D.doublePatch i w ∈ range D.positive ∪ range D.negative :=
    D.positive_union_negative.symm ▸ mem_univ _
  rcases hc with ⟨x, hx⟩ | ⟨x, hx⟩
  · obtain ⟨ha, hax⟩ := (D.doublePatch_eq_positive_iff i hz x).mp (he.trans hx.symm)
    obtain ⟨hb, hbx⟩ := (D.doublePatch_eq_positive_iff i hw x).mp hx.symm
    exact (D.e i).injOn (D.band i z ha hz.2) (D.band i w hb hw.2) (hax.trans hbx.symm)
  · obtain ⟨ha, hax⟩ := (D.doublePatch_eq_negative_iff i hz x).mp (he.trans hx.symm)
    obtain ⟨hb, hbx⟩ := (D.doublePatch_eq_negative_iff i hw x).mp hx.symm
    have hzinner : ‖z‖ ≤ 1 := by
      have hn := norm_pos_iff.mpr (D.doubleClosedAnnulus_ne_zero hz)
      rw [norm_circleReflection] at ha
      simpa using (inv_le_inv₀ zero_lt_one hn).mp (by simpa using ha)
    have hwinner : ‖w‖ ≤ 1 := by
      have hn := norm_pos_iff.mpr (D.doubleClosedAnnulus_ne_zero hw)
      rw [norm_circleReflection] at hb
      simpa using (inv_le_inv₀ zero_lt_one hn).mp (by simpa using hb)
    have hza := D.reflection_outer_of_inner hz hzinner
    have hwb := D.reflection_outer_of_inner hw hwinner
    have hh := (D.e i).injOn (D.band i _ ha hza.2) (D.band i _ hb hwb.2)
      (hax.trans hbx.symm)
    simpa using congrArg circleReflection hh

theorem isClosed_doubleClosedAnnulus (i : Fin D.count) : IsClosed (D.doubleClosedAnnulus i) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem isCompact_doubleClosedAnnulus (i : Fin D.count) : IsCompact (D.doubleClosedAnnulus i) :=
  (isCompact_closedBall (0 : ℂ) (D.r i)).of_isClosed_subset
    (D.isClosed_doubleClosedAnnulus i) (fun _ hz => by simpa using hz.2)

theorem isOpen_doubleAnnulus (i : Fin D.count) : IsOpen (D.doubleAnnulus i) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem doubleAnnulus_subset (i : Fin D.count) : D.doubleAnnulus i ⊆ D.doubleClosedAnnulus i :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem circleReflection_mem_doubleAnnulus {i : Fin D.count} {z : ℂ}
    (hz : z ∈ D.doubleAnnulus i) : circleReflection z ∈ D.doubleAnnulus i := by
  have hn : 0 < ‖z‖ := (inv_pos.mpr (zero_lt_one.trans (D.one_lt i))).trans hz.1
  have hr : 0 < D.r i := zero_lt_one.trans (D.one_lt i)
  constructor
  · rw [norm_circleReflection]
    exact (inv_lt_inv₀ hr hn).mpr hz.2
  · rw [norm_circleReflection]
    simpa using (inv_lt_inv₀ hn (inv_pos.mpr hr)).mpr hz.1

variable [T2Space X]

theorem doublePatch_continuousOn (i : Fin D.count) :
    ContinuousOn (D.doublePatch i) (D.doubleClosedAnnulus i) := by
  let T := {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ D.r i}
  let S := D.doubleClosedAnnulus i ∩ {z : ℂ | ‖z‖ ≤ 1}
  have hT : IsClosed T :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hS : IsClosed S := (D.isClosed_doubleClosedAnnulus i).inter
    (isClosed_le continuous_norm continuous_const)
  have he : D.doubleClosedAnnulus i = T ∪ S := by
    ext z
    change (_ ∧ _) ↔ (_ ∧ _) ∨ ((_ ∧ _) ∧ _)
    have hr : (D.r i)⁻¹ < 1 := by
      simpa using (inv_lt_inv₀ (zero_lt_one.trans (D.one_lt i)) zero_lt_one).mpr (D.one_lt i)
    grind
  rw [he, continuousOn_union_iff_of_isClosed hT hS,
    continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
  constructor
  · let g : T → K := fun z =>
      ⟨D.e i z, (D.side i _ (D.band i _ z.property.1 z.property.2)).mpr z.property.1⟩
    have hg : Continuous g := Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp ((D.e i).continuousOn.mono
        (show T ⊆ (D.e i).source from fun _ hz => D.band i _ hz.1 hz.2))) _
    have hf : T.domRestrict (D.doublePatch i) = D.positive ∘ g := funext fun z =>
      D.doublePatch_outer i z.property.1 z.property.2
    rw [hf]
    exact D.isClosedEmbedding_positive.continuous.comp hg
  · have hs : ∀ z ∈ S, 1 ≤ ‖circleReflection z‖ ∧ ‖circleReflection z‖ ≤ D.r i :=
      fun _ hz => D.reflection_outer_of_inner hz.1 hz.2
    have hc : ContinuousOn circleReflection S := fun z hz =>
      (circleReflection_continuousAt (D.doubleClosedAnnulus_ne_zero hz.1)).continuousWithinAt
    let g : S → K := fun z =>
      ⟨D.e i (circleReflection z),
        (D.side i _ (D.band i _ (hs z z.property).1 (hs z z.property).2)).mpr
          (hs z z.property).1⟩
    have hg : Continuous g := Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp ((D.e i).continuousOn.comp hc
        (fun z hz => D.band i _ (hs z hz).1 (hs z hz).2))) _
    have hf : S.domRestrict (D.doublePatch i) = D.negative ∘ g := funext fun z =>
      D.doublePatch_inner i (hs z z.property).1 (hs z z.property).2
    rw [hf]
    exact D.isClosedEmbedding_negative.continuous.comp hg

end RoundCoreCollars
end LowDimensionalTopology.Geometry.Surfaces
