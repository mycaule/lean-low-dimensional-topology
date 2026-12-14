/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreCollars

/-! A single closed coordinate disk crossing an attached seam. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

/-- Use the new disk inside the unit circle and the original collar outside it. -/
def patch (i : Fin D.count) (z : ℂ) : D.Space :=
  if h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ D.r i then
    D.core ⟨D.e i z, (D.side i z (D.band i z h.1 h.2)).mpr h.1⟩
  else if h : ‖z‖ ≤ 1 then D.caps (i, ⟨z, by simpa using h⟩)
  else D.caps (i, ⟨0, by simp⟩)

theorem patch_outer (i : Fin D.count) {z : ℂ} (hz : 1 ≤ ‖z‖) (hr : ‖z‖ ≤ D.r i) :
    D.patch i z = D.core ⟨D.e i z, (D.side i z (D.band i z hz hr)).mpr hz⟩ := by
  rw [patch, dite_eq_left (And.intro hz hr)]

theorem patch_inner (i : Fin D.count) (z : Disk) : D.patch i z.val = D.caps (i, z) := by
  have hz : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  rcases hz.eq_or_lt with he | hl
  · let w : Circle := ⟨z.val, show z.val ∈ Metric.sphere (0 : ℂ) 1 by simpa using he⟩
    rw [D.patch_outer i he.ge (hz.trans (D.one_lt i).le)]
    exact D.core_seam (i, w)
  · rw [patch, dite_eq_right (fun h => hl.not_ge h.1), dite_eq_left hz]

theorem patch_eq_core_iff (i : Fin D.count) {z : ℂ} (hr : ‖z‖ ≤ D.r i) (x : K) :
    D.patch i z = D.core x ↔ 1 ≤ ‖z‖ ∧ D.e i z = x.val := by
  by_cases h : 1 ≤ ‖z‖
  · rw [D.patch_outer i h hr, D.core_injective.eq_iff, Subtype.ext_iff]
    exact iff_and_self.mpr (fun _ => h)
  · have hz : ‖z‖ ≤ 1 := (not_le.mp h).le
    let w : Disk := ⟨z, by simpa using hz⟩
    change D.patch i w.val = D.core x ↔ _
    rw [D.patch_inner, eq_comm, D.core_eq_caps_iff]
    refine iff_of_false ?_ (fun h' => h h'.1)
    rintro ⟨a, _, ha⟩
    have he : (a.2 : ℂ) = z := congrArg (fun u : Fin D.count × Disk => u.2.val) ha
    exact h (he ▸ (show 1 ≤ ‖(a.2 : ℂ)‖ by simp))

theorem patch_eq_caps_iff (i : Fin D.count) {z : ℂ} (hr : ‖z‖ ≤ D.r i)
    (p : Fin D.count × Disk) :
    D.patch i z = D.caps p ↔ i = p.1 ∧ z = p.2.val := by
  by_cases h : ‖z‖ ≤ 1
  · let w : Disk := ⟨z, by simpa using h⟩
    change D.patch i w.val = D.caps p ↔ _
    rw [D.patch_inner, D.caps_injective.eq_iff, Prod.ext_iff, Subtype.ext_iff]
  · have hp : 1 < ‖z‖ := not_le.mp h
    rw [D.patch_outer i hp.le hr, D.core_eq_caps_iff]
    refine iff_of_false ?_ (fun h' => h (h'.2.symm ▸ (show ‖p.2.val‖ ≤ 1 by
      simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property)))
    rintro ⟨⟨j, a⟩, ha, _⟩
    have he : D.e j a = D.e i z := congrArg Subtype.val ha
    have hs := D.band i z hp.le hr
    have hji : j = i := by
      by_contra hn
      exact disjoint_left.mp (D.disjoint hn)
        ((D.e j).map_source (D.circle_mem_source j a)) (he.symm ▸ (D.e i).map_source hs)
    subst j
    have hez := (D.e i).injOn (D.circle_mem_source i a) hs he
    exact h (hez ▸ (show ‖(a : ℂ)‖ ≤ 1 by simp))

theorem patch_injOn (i : Fin D.count) :
    InjOn (D.patch i) (Metric.closedBall (0 : ℂ) (D.r i)) := by
  intro z hz w hw he
  have hrz : ‖z‖ ≤ D.r i := by simpa using hz
  have hrw : ‖w‖ ≤ D.r i := by simpa using hw
  have hc : D.patch i w ∈ range D.core ∪ range D.caps := D.core_union_caps.symm ▸ mem_univ _
  rcases hc with ⟨x, hx⟩ | ⟨p, hp⟩
  · obtain ⟨ha, hax⟩ := (D.patch_eq_core_iff i hrz x).mp (he.trans hx.symm)
    obtain ⟨hb, hbx⟩ := (D.patch_eq_core_iff i hrw x).mp hx.symm
    exact (D.e i).injOn (D.band i z ha hrz) (D.band i w hb hrw) (hax.trans hbx.symm)
  · exact ((D.patch_eq_caps_iff i hrz p).mp (he.trans hp.symm)).2.trans
      ((D.patch_eq_caps_iff i hrw p).mp hp.symm).2.symm

variable [T2Space X]

theorem patch_continuousOn (i : Fin D.count) :
    ContinuousOn (D.patch i) (Metric.closedBall (0 : ℂ) (D.r i)) := by
  let T := {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ D.r i}
  have hT : IsClosed T :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have he : Metric.closedBall (0 : ℂ) (D.r i) = Metric.closedBall (0 : ℂ) 1 ∪ T := by
    ext z
    simp only [T, Metric.mem_closedBall, dist_zero_right, mem_union, mem_ofPred_eq]
    grind [D.one_lt i]
  rw [he, continuousOn_union_iff_of_isClosed Metric.isClosed_closedBall hT,
    continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
  constructor
  · have hf : (Metric.closedBall (0 : ℂ) 1).domRestrict (D.patch i) =
        fun z => D.caps (i, z) := funext (D.patch_inner i)
    rw [hf]
    exact D.isClosedEmbedding_caps.continuous.comp (continuous_const.prodMk continuous_id)
  · let g : T → K := fun z =>
      ⟨D.e i z, (D.side i _ (D.band i _ z.property.1 z.property.2)).mpr z.property.1⟩
    have hg : Continuous g := Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp
        ((D.e i).continuousOn.mono (show T ⊆ _ from fun _ hz => D.band i _ hz.1 hz.2))) _
    have hf : T.domRestrict (D.patch i) = D.core ∘ g := funext fun z =>
      D.patch_outer i z.property.1 z.property.2
    rw [hf]
    exact D.isClosedEmbedding_core.continuous.comp hg

end RoundCoreCollars


end LowDimensionalTopology.Geometry.Surfaces
