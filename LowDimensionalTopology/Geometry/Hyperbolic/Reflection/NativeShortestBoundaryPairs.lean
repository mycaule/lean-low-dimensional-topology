/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamMirrorSides
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonOrthogonals
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Pencils.NativeHyperbolicPencils

/-! Native endpoint minima are transported by genuine isometries of the
complete legal endpoint sets. Actual nearest-foot and hyperbolic-pencil
uniqueness identify their common perpendicular and its literal feet. These
minima will be derived from original all-rectifiable shortestness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Actual endpoint minimality is preserved by a genuine native isometry
which preserves both complete legal endpoint sets. -/
theorem native_shortest_pair_isometry
    (A B : Set ℍ) (u v : ℍ) (ι : ℍ ≃ᵢ ℍ)
    (hA : ι '' A = A) (hB : ι '' B = B)
    (hmin : ∀ a ∈ A, ∀ b ∈ B, dist u v ≤ dist a b) :
    ∀ a ∈ A, ∀ b ∈ B, dist (ι u) (ι v) ≤ dist a b := by
  intro a ha b hb
  have ha' : ι.symm a ∈ A := by
    rw [← hA] at ha
    obtain ⟨a', ha', hea⟩ := ha
    simpa only [← hea, ι.symm_apply_apply] using ha'
  have hb' : ι.symm b ∈ B := by
    rw [← hB] at hb
    obtain ⟨b', hb', heb⟩ := hb
    simpa only [← heb, ι.symm_apply_apply] using hb'
  have h := hmin (ι.symm a) ha' (ι.symm b) hb'
  rwa [← ι.dist_eq u v, ← ι.dist_eq (ι.symm a) (ι.symm b),
    ι.apply_symm_apply, ι.apply_symm_apply] at h

/-- A globally shortest native endpoint pair cannot be separated by an
actual mirror preserving its entire target endpoint set. -/
theorem native_shortest_pair_normal_mul_nonneg
    (A B : Set ℍ) (u v : ℍ) (hu : u ∈ A) (hv : v ∈ B)
    (hmin : ∀ a ∈ A, ∀ b ∈ B, dist u v ≤ dist a b)
    (L : HalfPlaneLine) (hB : L.reflection '' B ⊆ B) :
    0 ≤ L.normalTimeAt u * L.normalTimeAt v := by
  by_contra hn
  have hs := L.reflection_dist_lt_of_normal_mul_neg u v (lt_of_not_ge hn)
  have hlegal := hB (mem_image_of_mem L.reflection hv)
  exact (not_le_of_gt hs) (hmin u hu (L.reflection v) hlegal)


/-- A genuinely minimizing pair of points on two complete native lines
is their actual common perpendicular, with its given two endpoints. -/
theorem HalfPlaneLine.exists_common_perpendicular_of_minimizing_endpoints
    (L K : HalfPlaneLine) (u v : ℍ) (hu : u ∈ L.carrier) (hv : v ∈ K.carrier) (hne : u ≠ v)
    (hmin : ∀ a ∈ L.carrier, ∀ b ∈ K.carrier, dist u v ≤ dist a b) :
    ∃ N : HalfPlaneLine, L.OrthogonalAt N u ∧ K.OrthogonalAt N v := by
  have hnearL : L.pointDist v = dist v u := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem hu)
    apply (Metric.le_infDist ⟨u, hu⟩).mpr
    intro a ha
    simpa only [dist_comm] using hmin a ha v hv
  have hnearK : K.pointDist u = dist u v := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem hv)
    exact (Metric.le_infDist ⟨v, hv⟩).mpr (fun b hb => hmin u hu b hb)
  obtain ⟨N, huN, hvN⟩ := exists_halfPlaneLine_through u v hne
  exact ⟨N, L.orthogonalAt_of_nearest N hu huN hvN hne.symm hnearL,
    K.orthogonalAt_of_nearest N hv hvN huN hne hnearK⟩

/-- Two distinct genuine perpendicular feet determine the only common
perpendicular and both actual feet. This uses the actual hyperbolic pencil
separation and closest-foot uniqueness, rather than a schematic hexagon. -/
theorem HalfPlaneLine.common_perpendicular_feet_eq
    (S L K N : HalfPlaneLine) (a b u v : ℍ) (hab : a ≠ b)
    (ha : S.OrthogonalAt L a) (hb : S.OrthogonalAt K b)
    (hu : L.OrthogonalAt N u) (hv : K.OrthogonalAt N v) : u = a ∧ v = b := by
  have hsymm {A B : HalfPlaneLine} {p : ℍ} (h : A.OrthogonalAt B p) : B.OrthogonalAt A p :=
    ⟨h.2.1, h.1, (real_inner_comm _ _).trans h.2.2⟩
  have hne : L ≠ K := by
    intro he
    have hdist := S.pointDist_eq_dist_of_perpendicular K b a hb (he ▸ ha.2.1)
    rw [show S.pointDist a = 0 from Metric.infDist_zero_of_mem ha.1] at hdist
    exact hab (dist_eq_zero.mp hdist.symm)
  have hD : L.HDisjoint K := hHyperbolicPencil_members_hDisjoint S
    ⟨a, hsymm ha⟩ ⟨b, hsymm hb⟩ hne
  have hNS : N = S := (L.existsUnique_commonOrthogonal K hD).unique
    ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨a, hsymm ha⟩, ⟨b, hsymm hb⟩⟩
  have huS : L.OrthogonalAt S u := hNS ▸ hu
  have hvS : K.OrthogonalAt S v := hNS ▸ hv
  exact ⟨(L.exists_unique_orthogonal_foot b).unique
    ⟨hu.1, S, hb.1, huS⟩ ⟨ha.2.1, S, hb.1, hsymm ha⟩,
    (K.exists_unique_orthogonal_foot a).unique
      ⟨hv.1, S, ha.1, hvS⟩ ⟨hb.2.1, S, ha.1, hsymm hb⟩⟩

end LowDimensionalTopology.Geometry.Hyperbolic
