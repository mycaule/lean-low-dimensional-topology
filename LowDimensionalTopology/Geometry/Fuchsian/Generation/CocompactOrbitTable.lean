/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.Generation.CocompactOrbitHom

/-! Finite multiplication tables of uniformly separated, cobounded
orbits. Equality of two such tables gives an actual group isomorphism
with a uniform displacement bound on short generators. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Fuchsian

open scoped UpperHalfPlane
open Filter Metric Hyperbolic

namespace CocompactOrbit

variable {G H ι : Type} [Group G] [Group H] {D δ : ℝ}

/-- An enumeration of the displacement ball. Repetitions are allowed
so a common index set works for all orbits. -/
structure ShortList (A : CocompactOrbit G D) (ι : Type) where
  entry : ι → G
  small : ∀ i, A.disp (entry i) ≤ 6 * D + 2
  covers : ∀ a, A.disp a ≤ 6 * D + 2 → ∃ i, entry i = a

variable {A : CocompactOrbit G D} {B : CocompactOrbit H D}

/-- Every uniformly separated orbit has a short list on the same
finite set of indices determined just by the two metric bounds. -/
theorem common_list_index (hD : 0 < D) (hδ : 0 < δ) :
    ∃ T : Set ℍ, T.Finite ∧ ∀ A : CocompactOrbit G D,
      (∀ a b, a ≠ b → δ ≤ dist (A.point a) (A.point b)) → Nonempty (ShortList A T) := by
  obtain ⟨T, _, ht, hs⟩ := (isCompact_closedBall UpperHalfPlane.I (6 * D + 2)).finite_cover_balls
    (half_pos hδ)
  refine ⟨T, ht, fun A ha => ?_⟩
  have h (z : T) : ∃ a, A.disp a ≤ 6 * D + 2 ∧
      ∀ b, A.disp b ≤ 6 * D + 2 → dist (A.point b) z.val < δ / 2 → a = b := by
    by_cases hmem : ∃ a, A.disp a ≤ 6 * D + 2 ∧ dist (A.point a) z.val < δ / 2
    · obtain ⟨a, h₁, h₂⟩ := hmem
      refine ⟨a, h₁, fun b _ hb => ?_⟩
      by_contra hne
      linarith [ha a b hne, dist_triangle_right (A.point a) (A.point b) z.val]
    · exact ⟨1, by rw [disp_one]; linarith, fun b hb hb' => (hmem ⟨b, hb, hb'⟩).elim⟩
  choose c hc he using h
  refine ⟨⟨c, hc, fun a h₁ => ?_⟩⟩
  have hm : A.point a ∈ closedBall UpperHalfPlane.I (6 * D + 2) := by
    rw [mem_closedBall, ← A.base, dist_comm]
    exact h₁
  obtain ⟨z, hz, h₂⟩ := mem_iUnion₂.mp (hs hm)
  exact ⟨⟨z, hz⟩, he ⟨z, hz⟩ a h₁ h₂⟩

namespace ShortList

/-- Equality, the partial multiplication table and the subset of shorter
generators. These are finite data when the index set is finite. -/
def table (P : ShortList A ι) : Set (ι × ι) × Set (ι × ι × ι) × Set ι :=
  ({ij | P.entry ij.1 = P.entry ij.2},
    {ijk | P.entry ijk.1 * P.entry ijk.2.1 = P.entry ijk.2.2},
    {i | A.disp (P.entry i) ≤ 2 * D + 1})

theorem short_iff (P : ShortList A ι) (Q : ShortList B ι) (h : P.table = Q.table) (i : ι) :
    A.disp (P.entry i) ≤ 2 * D + 1 ↔ B.disp (Q.entry i) ≤ 2 * D + 1 := by
  change i ∈ P.table.2.2 ↔ i ∈ Q.table.2.2
  rw [h]

private theorem matching_hom (hD : 0 < D) (P : ShortList A ι) (Q : ShortList B ι)
    (h : P.table = Q.table) :
    ∃ F : G →* H, ∀ i, A.disp (P.entry i) ≤ 2 * D + 1 → F (P.entry i) = Q.entry i := by
  have he (i j : ι) (hij : P.entry i = P.entry j) : Q.entry i = Q.entry j := by
    change (i,j) ∈ Q.table.1
    rw [← h]
    exact hij
  have hf (g : G) : ∃ b, ∀ i, P.entry i = g → b = Q.entry i := by
    by_cases hg : g ∈ range P.entry
    · obtain ⟨i, rfl⟩ := hg
      exact ⟨_, fun j hj => he i j hj.symm⟩
    · exact ⟨1, fun i hi => (hg ⟨i, hi⟩).elim⟩
  choose f hfe using hf
  have hm (a b : G) (ha : A.disp a ≤ 6 * D + 2) (hb : A.disp b ≤ 6 * D + 2)
      (hc : A.disp (a * b) ≤ 6 * D + 2) : f (a * b) = f a * f b := by
    obtain ⟨i, hi⟩ := P.covers _ ha
    obtain ⟨j, hj⟩ := P.covers _ hb
    obtain ⟨k, hk⟩ := P.covers _ hc
    rw [hfe _ k hk, hfe _ i hi, hfe _ j hj]
    symm
    change (i, j, k) ∈ Q.table.2.1
    rw [← h]
    exact (congrArg₂ (· * ·) hi hj).trans hk.symm
  have h1 : f 1 = 1 := by
    have hsmall : A.disp 1 ≤ 6 * D + 2 := by rw [disp_one]; linarith
    have h₁ := hm 1 1 hsmall hsmall (by rwa [one_mul])
    rw [one_mul] at h₁
    exact mul_left_cancel (h₁.symm.trans (mul_one _).symm)
  obtain ⟨F, hF⟩ := A.extend_short_hom hD f h1 hm
  exact ⟨F, fun i hi => (hF _ hi).trans (hfe _ i rfl)⟩

private theorem left_inverse_of_short (hD : 0 < D) (P : ShortList A ι) (Q : ShortList B ι)
    (h : P.table = Q.table) (F : G →* H) (K : H →* G)
    (hf : ∀ i, A.disp (P.entry i) ≤ 2 * D + 1 → F (P.entry i) = Q.entry i)
    (hk : ∀ i, B.disp (Q.entry i) ≤ 2 * D + 1 → K (Q.entry i) = P.entry i) :
    Function.LeftInverse K F := by
  intro a
  induction a using A.short_induction with
  | h1 => rw [map_one, map_one]
  | hstep g s hs ih =>
    obtain ⟨i, rfl⟩ := P.covers s (by linarith)
    rw [map_mul, map_mul, ih, hf i hs, hk i ((P.short_iff Q h i).mp hs)]

/-- Matching finite tables give an actual isomorphism respecting all
short labels, even if the enumeration contains repetitions. -/
theorem exists_equiv (hD : 0 < D) (P : ShortList A ι) (Q : ShortList B ι)
    (h : P.table = Q.table) :
    ∃ e : G ≃* H, ∀ g, A.disp g ≤ 2 * D + 1 → B.disp (e g) ≤ 2 * D + 1 := by
  obtain ⟨F, hf⟩ := matching_hom hD P Q h
  obtain ⟨K, hk⟩ := matching_hom hD Q P h.symm
  have hfK := left_inverse_of_short hD P Q h F K hf hk
  have hkF := left_inverse_of_short hD Q P h.symm K F hk hf
  refine ⟨⟨⟨F, K, hfK, hkF⟩, F.map_mul⟩, fun g hg => ?_⟩
  obtain ⟨i, rfl⟩ := P.covers g (by linarith)
  change B.disp (F (P.entry i)) ≤ _
  rw [hf i hg]
  exact (P.short_iff Q h i).mp hg

end ShortList
end CocompactOrbit

end LowDimensionalTopology.Geometry.Fuchsian
