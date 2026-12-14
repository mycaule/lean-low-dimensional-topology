/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestSeamChamberEndpoints
public import LowDimensionalTopology.Geometry.Polygon.Development.PoincarePairedSideStars

/-! A genuine shortest endpoint pair with its source on an original mirror
can be placed in the original closed chamber by reflecting only its target.
The source stays fixed and the complete legal target set remains unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set InnerProductGeometry
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

include hin hout

/-- If the source of a genuine shortest pair is on an original mirror,
reflecting only its target in that mirror places the pair in the original
closed chamber. The source remains the same actual native point, and the
entire target endpoint set remains legal. -/
theorem annularMirrors_shortest_pair_exists_target_mem_chamber
    (A B : Set ℍ) (u v : ℍ) (hu : u ∈ A) (hv : v ∈ B)
    (huC : u ∈ annularClosedMirrorChamber E r x)
    (l : Fin 3) (hul : u ∈ (S l).carrier)
    (hB : ∀ k : Fin 3, (S k).reflection '' B ⊆ B)
    (hmin : ∀ a ∈ A, ∀ b ∈ B, dist u v ≤ dist a b) :
    ∃ w : ℍ, (w = v ∨ w = (S l).reflection v) ∧
      w ∈ B ∧ w ∈ annularClosedMirrorChamber E r x ∧
      ∀ a ∈ A, ∀ b ∈ B, dist u w ≤ dist a b := by
  classical
  let c : Fin 3 → ℝ := ![-1, 1, -1]
  have hchamber (z : ℍ) : z ∈ annularClosedMirrorChamber E r x ↔
      ∀ k : Fin 3, 0 ≤ (S k).normalTimeAt z * c k := by
    rw [annularClosedMirrorChamber_iff_normal_signs E r x hE hr]
    constructor
    · intro hz k
      fin_cases k
      · change 0 ≤ (S 0).normalTimeAt z * (-1)
        linarith [hz.1]
      · change 0 ≤ (S 1).normalTimeAt z * 1
        simpa only [mul_one] using hz.2.1
      · change 0 ≤ (S 2).normalTimeAt z * (-1)
        linarith [hz.2.2]
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      norm_num [c] at h0 h1 h2
      exact ⟨by linarith, h1, by linarith⟩
  obtain ⟨hd01, hd02, hd12⟩ := annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  have hd (a b : Fin 3) (hab : a ≠ b) : Disjoint (S a).carrier (S b).carrier := by
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hd01.2.2
    · exact hd02.2.2
    · exact hd01.2.2.symm
    · exact (hab rfl).elim
    · exact hd12.2.2
    · exact hd02.2.2.symm
    · exact hd12.2.2.symm
    · exact (hab rfl).elim
  let w : ℍ := if 0 ≤ (S l).normalTimeAt v * c l then v else (S l).reflection v
  have hw : w = v ∨ w = (S l).reflection v := by
    dsimp only [w]
    split_ifs <;> simp
  have hwB : w ∈ B := by
    rcases hw with he | he
    · exact he ▸ hv
    · exact he ▸ hB l (mem_image_of_mem _ hv)
  have hdist : dist u w = dist u v := by
    rcases hw with he | he
    · rw [he]
    · rw [he]
      have h := (halfPlaneLineReflectionIsometry (S l)).dist_eq u v
      change dist ((S l).reflection u) ((S l).reflection v) = dist u v at h
      rwa [((S l).reflection_fixed_iff u).mpr hul] at h
  have hwmin : ∀ a ∈ A, ∀ b ∈ B, dist u w ≤ dist a b := by
    rw [hdist]
    exact hmin
  have hwl : 0 ≤ (S l).normalTimeAt w * c l := by
    dsimp only [w]
    split_ifs with hs
    · exact hs
    · rw [HalfPlaneLine.normalTimeAt_self_reflection]
      nlinarith [lt_of_not_ge hs]
  have hwC : w ∈ annularClosedMirrorChamber E r x := by
    apply (hchamber w).mpr
    intro k
    by_cases hkl : k = l
    · simpa only [hkl] using hwl
    have hnu : (S k).normalTimeAt u ≠ 0 := by
      intro he
      exact disjoint_left.mp (hd k l hkl) (((S k).normalTimeAt_eq_zero_iff u).mp he) hul
    have hc : c k ≠ 0 := by fin_cases k <;> norm_num [c]
    have hpos : 0 < (S k).normalTimeAt u * c k :=
      lt_of_le_of_ne ((hchamber u).mp huC k) (mul_ne_zero hnu hc).symm
    have hp := native_shortest_pair_normal_mul_nonneg A B u w hu hwB hwmin (S k) (hB k)
    have hm : 0 ≤ ((S k).normalTimeAt u * c k) * ((S k).normalTimeAt w * c k) := by
      calc
        _ = ((S k).normalTimeAt u * (S k).normalTimeAt w) * (c k) ^ 2 := by ring
        _ ≥ 0 := mul_nonneg hp (sq_nonneg _)
    by_contra hn
    exact (not_lt_of_ge hm) (mul_neg_of_pos_of_neg hpos (lt_of_not_ge hn))
  exact ⟨w, hw, hwB, hwC, hwmin⟩

end LowDimensionalTopology.Geometry.Hyperbolic
