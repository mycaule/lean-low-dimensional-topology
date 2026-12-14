/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.DiscMatch
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassHomeomorph

/-! Finite genuine closed discs can be moved away from any prescribed
essential circle with nonempty complement. A single actual surface chart
contains the target disc family, and the actual finite disc-matching
homeomorphism transports the original circle to the cap complement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Metric

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- Every nonempty open subset of a closed surface contains any specified
finite number of pairwise disjoint genuine closed discs. -/
theorem exists_disjoint_closed_discs_in_open
    {S : Type} [TopologicalSpace S] (hS : IsClosedSurface S)
    (U : Set S) (hU : IsOpen U) (hne : U.Nonempty) (n : ℕ) :
    ∃ A : Fin n → Set S,
      (∀ i, IsClosedDisc (A i)) ∧ (∀ i, A i ⊆ U) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) := by
  let := hS.2.1
  obtain ⟨p, hp⟩ := hne
  let R : ℝ := 3 * n + 2
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨V, h, g, c, hVU, _hzero⟩ := (hS.2.2 p).exists_ballChart hU hp hR
  let center (i : Fin n) : ℂ := (3 * (i.val : ℝ) : ℝ)
  have hcenter (i : Fin n) : ‖center i‖ = 3 * (i.val : ℝ) := by
    simp only [center, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hsub (i : Fin n) : closedBall (center i) 1 ⊆ ball (0 : ℂ) R := by
    intro z hz
    have hdist : ‖z - center i‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hnorm : ‖z‖ ≤ 1 + 3 * (i.val : ℝ) := by
      calc
        ‖z‖ = ‖(z - center i) + center i‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - center i‖ + ‖center i‖ := norm_add_le _ _
        _ ≤ 1 + 3 * (i.val : ℝ) := by rw [hcenter]; linarith
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    rw [mem_ball_zero_iff]
    dsimp only [R]
    linarith
  have hd (i : Fin n) : IsClosedDisc (closedBall (center i) 1) :=
    (isClosedDisc_of_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨center i, mem_ball_self (by norm_num)⟩) isBounded_closedBall isClosed_closedBall).1
  refine ⟨fun i => g '' closedBall (center i) 1, fun i => (c.image_disc (hd i) (hsub i)).1,
    fun i => (image_subset_iff.mpr (fun _ hz => c.gm (hsub i hz))).trans hVU, ?_⟩
  intro i j hij
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hgap : 1 ≤ |(i.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne hval with hlt | hlt
    · have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have hle : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      rw [abs_of_pos (by linarith)]
      linarith
  have hdist : (1 : ℝ) + 1 < dist (center i) (center j) := by
    rw [dist_eq_norm]
    change 1 + 1 < ‖((3 * (i.val : ℝ) : ℝ) : ℂ) - ((3 * (j.val : ℝ) : ℝ) : ℂ)‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
    norm_num
    linarith
  have hdis := closedBall_disjoint_closedBall hdist
  apply disjoint_left.mpr
  rintro x ⟨z, hz, rfl⟩ ⟨w, hw, hweq⟩
  have hzw : w = z := c.hg.injOn (hsub j hw) (hsub i hz) hweq
  exact disjoint_left.mp hdis hz (hzw ▸ hw)

/-- A prescribed essential circle with nonempty complement can be moved
into the complement of any finite disjoint family of genuine closed discs.
It remains essential in the ORIGINAL closed surface. -/
theorem exists_essential_circle_avoiding_finite_closed_discs
    {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : IsClosedSurface S) (n : ℕ) (A : Fin n → Set S)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (c : EssentialSimpleCircle S) (hne : (range c.val)ᶜ.Nonempty) :
    ∃ d : EssentialSimpleCircle S, range d.val ⊆ (⋃ i, A i)ᶜ := by
  let := hS.2.1
  have hclosed : IsClosed (range c.val) := isCompact_range c.val.continuous |>.isClosed
  obtain ⟨B, hB, hBsub, hBdis⟩ := exists_disjoint_closed_discs_in_open hS _ hclosed.isOpen_compl hne n
  obtain ⟨e, he, _hfix⟩ := exists_disc_family_match (κ := Fin 0) hS
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    A B hA hB hdis hBdis (by intro i k; exact Fin.elim0 k) (by intro i k; exact Fin.elim0 k)
  refine ⟨c.mapHomeomorph e.symm, ?_⟩
  rintro x ⟨z, rfl⟩ hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hE : e (e.symm (c.val z)) ∈ B i := he i ▸ mem_image_of_mem e hi
  rw [e.apply_symm_apply] at hE
  exact hBsub i hE (mem_range_self z)

end LowDimensionalTopology.Geometry.Surfaces
