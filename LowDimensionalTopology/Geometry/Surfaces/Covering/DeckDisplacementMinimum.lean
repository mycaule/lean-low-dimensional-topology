/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Covering.UniversalDeck
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.SynchronizedContraction

/-! Displacement minima for a second invariant distance on the upper half-plane.
Compactness of the quotient gives one lower traversal cost for unit steps
and leaves only finitely many relevant conjugates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open scoped UpperHalfPlane ENNReal
open Metric
namespace DeckMinimum

variable {X : Type*} [TopologicalSpace X] {p : ℍ → X}

/-- A compact surface covered by the upper half-plane admits representatives
in one fixed hyperbolic ball. -/
theorem exists_radius [CompactSpace X] (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ∃ r : ℝ, ∀ z : ℍ, ∃ g : deck p, dist (g • z) UpperHalfPlane.I ≤ r := by
  let U := fun n : ℕ => p '' ball UpperHalfPlane.I (n : ℝ)
  have hc : (univ : Set X) ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨z, rfl⟩ := hs x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
    exact mem_iUnion.mpr ⟨n, z, mem_ball.mpr hn, rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U (fun _ => hp.isOpenMap _ isOpen_ball) hc
  refine ⟨↑(F.sup id), fun z => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hF (mem_univ (p z)))
  obtain ⟨hnF, w, hw, he⟩ := mem_iUnion.mp hn
  obtain ⟨g, hg⟩ := covering_exists_deck_map hp z w he.symm
  refine ⟨g, ?_⟩
  rw [hg]
  exact (mem_ball.mp hw).le.trans (Nat.cast_le.mpr (Finset.le_sup (f := id) hnF))

variable (D : ℍ → ℍ → ℝ≥0∞)
    (hcont : Continuous (fun x : ℍ × ℍ => D x.1 x.2))
    (hinv : ∀ (a : deck p) z w, D (a • z) (a • w) = D z w)
    (hpos : ∀ z w, z ≠ w → 0 < D z w)

omit [TopologicalSpace X] in
include hcont hinv hpos in
theorem lower_unit (hiso : ∀ a : deck p, Isometry (fun z : ℍ => a • z))
    {r : ℝ} (hr : ∀ z : ℍ, ∃ g : deck p, dist (g • z) UpperHalfPlane.I ≤ r) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ a b : ℍ, dist a b = 1 → ε ≤ D a b := by
  let K := closedBall UpperHalfPlane.I r ×ˢ closedBall UpperHalfPlane.I (r + 1)
  let A := K ∩ {x : ℍ × ℍ | dist x.1 x.2 = 1}
  have hA : IsCompact A :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
  have h (a b : ℍ) (h1 : dist a b = 1) : ∃ x ∈ A, D x.1 x.2 = D a b := by
    obtain ⟨g, hg⟩ := hr a
    have he : dist (g • a) (g • b) = 1 := ((hiso g).dist_eq _ _).trans h1
    refine ⟨(g • a, g • b), ⟨⟨mem_closedBall.mpr hg, mem_closedBall.mpr ?_⟩, he⟩, hinv g a b⟩
    exact (dist_triangle_left _ _ (g • a)).trans (by dsimp only; rw [he, add_comm]; gcongr)
  by_cases hn : A.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hA.exists_isMinOn hn hcont.continuousOn
    have he : dist x.1 x.2 = 1 := hx.2
    refine ⟨_, hpos x.1 x.2 (dist_pos.mp (by rw [he]; norm_num)), fun a b hab => ?_⟩
    obtain ⟨y, hy, hye⟩ := h a b hab
    exact (hmin hy).trans_eq hye
  · refine ⟨1, one_pos, fun a b hab => ?_⟩
    obtain ⟨x, hx, _⟩ := h a b hab
    exact (hn ⟨x, hx⟩).elim

/-- Each complete hyperbolic unit of travel uses at least ε of the second length. -/
theorem coarse_bound {ε : ℝ≥0∞} (he : ∀ a b : ℍ, dist a b = 1 → ε ≤ D a b)
    (hsplit : ∀ a b, 1 < dist a b → ∃ c, dist a c = 1 ∧ D a c + D c b ≤ D a b)
    (n : ℕ) (a b : ℍ) (hd : D a b < n * ε) : dist a b ≤ n := by
  induction n generalizing a with
  | zero => simp at hd
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm] at hd
    by_cases h : 1 < dist a b
    · obtain ⟨c, hc, hsum⟩ := hsplit a b h
      have hlt : D c b < n * ε := by
        by_contra! h'
        exact hd.not_ge ((add_le_add (he a c hc) h').trans hsum)
      exact (dist_triangle a c b).trans (by rw [hc, Nat.cast_succ, add_comm]; gcongr; exact ih c hlt)
    · exact (le_of_not_gt h).trans (by simp)

include hcont hinv hpos in
/-- A displacement minimum for each specified deck transformation. Pulling
the minimizing point back keeps the given element, even if the quotient
requires several conjugates to achieve compactness. -/
theorem attained [CompactSpace X] [T2Space X] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hiso : ∀ a : deck p, Isometry (fun z : ℍ => a • z))
    (hfin : ∀ a b, D a b < ⊤)
    (hsplit : ∀ a b, 1 < dist a b → ∃ c, dist a c = 1 ∧ D a c + D c b ≤ D a b)
    (A : deck p) : ∃ z : ℍ, ∀ w : ℍ, D z (A • z) ≤ D w (A • w) := by
  let := covering_deck_properlyDiscontinuous hp
  obtain ⟨r, hr⟩ := exists_radius hp hs
  obtain ⟨ε, he, hunit⟩ := lower_unit D hcont hinv hpos hiso hr
  let o := UpperHalfPlane.I
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt he.ne' (hfin o (A • o)).ne
  let K := closedBall o r
  let F := {g : deck p | ((fun z : ℍ => g • z) '' K ∩ closedBall o (n + r)).Nonempty}
  have hF : F.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  let C := F ∩ range (fun g : deck p => g * A * g⁻¹)
  let V := ⋃ g ∈ C, (fun z : ℍ => D z (g • z)) '' K
  have hV : IsCompact V := by
    refine (hF.inter_of_left _).isCompact_biUnion fun g _ => ?_
    exact (isCompact_closedBall _ _).image
      (hcont.comp (continuous_id.prodMk g.val.continuous))
  have hmem (w : ℍ) (hw : D w (A • w) ≤ D o (A • o)) : D w (A • w) ∈ V := by
    obtain ⟨g, hg⟩ := hr w
    let B := g * A * g⁻¹
    have hB : B • (g • w) = g • (A • w) := by
      rw [← mul_smul, show B * g = g * A by simp only [B, mul_assoc, inv_mul_cancel, mul_one],
        mul_smul]
    have hd : D (g • w) (B • (g • w)) = D w (A • w) := by rw [hB, hinv]
    have hb := coarse_bound D hunit hsplit n _ _ (hd.trans_le hw |>.trans_lt hn)
    have hg' : g • w ∈ K := mem_closedBall.mpr hg
    have hb' : B ∈ F := by
      refine ⟨_, ⟨g • w, hg', rfl⟩, mem_closedBall.mpr ?_⟩
      exact (dist_triangle_left _ _ (g • w)).trans (add_le_add hb hg)
    exact mem_iUnion₂.mpr ⟨B, ⟨hb', g, rfl⟩, g • w, hg', hd⟩
  obtain ⟨v, hv, hmin⟩ := hV.exists_isMinOn ⟨_, hmem o le_rfl⟩ continuousOn_id
  obtain ⟨B, ⟨_, g, rfl⟩, z, _, rfl⟩ := mem_iUnion₂.mp hv
  refine ⟨g⁻¹ • z, fun w => ?_⟩
  have heq : D (g⁻¹ • z) (A • g⁻¹ • z) = D z ((g * A * g⁻¹) • z) := by
    rw [← hinv g, smul_inv_smul, mul_smul, mul_smul]
  rw [heq]
  rcases le_total (D w (A • w)) (D o (A • o)) with h | h
  · exact hmin (hmem w h)
  · exact (hmin (hmem o le_rfl)).trans h

end DeckMinimum


end LowDimensionalTopology.Geometry.Surfaces
