/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The ray and quotient-fiber arguments are adapted from
Li-Zhong-QC-formalization, commit 1c0d5473c020b66ed5106331a38a61536760b9b2,
LiZhongQC/Lemmas/StdGenChordLoops.lean. They are applied to the original
native midpoint paths using the existing closed-relation description.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedCanonicalChordLifts

/-!
# Simplicity of the prescribed handle chords

The actual period-one midpoint paths are simple modulo their full period.
The a- and b-chord loops meet only at their common center, at integer times.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Surfaces.HandleChord
open HandlePresentation

/-- The literal radial representative of a chord at a parameter in the unit interval. -/
def chordPoint (g : ℕ) (u v : ℝ) (t : unitInterval) : HandleSeparation.Disc :=
  if ht : t.val ≤ 1 / 2 then
    ⟨((2 * t.val : ℝ) : ℂ) * (boundaryPoint g u : ℂ),
      radial_mem g u ⟨2 * t.val, by linarith [t.property.1], by linarith⟩⟩
  else
    ⟨((2 * (1 - t.val) : ℝ) : ℂ) * (boundaryPoint g v : ℂ),
      radial_mem g v ⟨2 * (1 - t.val), by linarith [t.property.2],
        by linarith [not_le.mp ht]⟩⟩

theorem chordPoint_left (g : ℕ) (u v : ℝ) (t : unitInterval) (ht : t.val ≤ 1 / 2) :
    (chordPoint g u v t : ℂ) = ((2 * t.val : ℝ) : ℂ) * (boundaryPoint g u : ℂ) := by
  simp only [chordPoint, dite_eq_left ht]

theorem chordPoint_right (g : ℕ) (u v : ℝ) (t : unitInterval) (ht : 1 / 2 < t.val) :
    (chordPoint g u v t : ℂ) =
      ((2 * (1 - t.val) : ℝ) : ℂ) * (boundaryPoint g v : ℂ) := by
  simp only [chordPoint, dite_eq_right (not_le.mpr ht)]

theorem chordPoint_norm (g : ℕ) (u v : ℝ) (t : unitInterval) :
    ‖(chordPoint g u v t : ℂ)‖ =
      if t.val ≤ 1 / 2 then 2 * t.val else 2 * (1 - t.val) := by
  have hn (w : ℝ) : ‖(boundaryPoint g w : ℂ)‖ = 1 := handleBoundaryPoint_norm _
  by_cases ht : t.val ≤ 1 / 2
  · rw [ite_eq_left ht, chordPoint_left g u v t ht, norm_mul, hn, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.property.1])]
  · rw [ite_eq_right ht, chordPoint_right g u v t (not_le.mp ht), norm_mul, hn, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.property.2])]

theorem chordPoint_midpoint (g : ℕ) (u v : ℝ) :
    chordPoint g u v ⟨1 / 2, by norm_num, by norm_num⟩ = boundaryPoint g u := by
  apply Subtype.ext
  rw [chordPoint_left g u v _ (by norm_num)]
  norm_num

private theorem radialChord_apply (g : ℕ) (u v : ℝ)
    (h : boundaryImage g u = boundaryImage g v) (t : unitInterval) :
    ((radialPath g u).trans ((radialPath g v).symm.cast h rfl)) t =
      projection g (chordPoint g u v t) := by
  rw [Path.trans_apply]
  unfold chordPoint
  split_ifs with ht
  · rfl
  · apply congrArg (projection g)
    apply Subtype.ext
    change (((1 - (2 * t.val - 1) : ℝ) : ℂ) * (boundaryPoint g v : ℂ)) = _
    congr 1
    push_cast
    ring

theorem aChord_apply {g : ℕ} (i : Fin g) (t : unitInterval) :
    aChord i t = projection g (chordPoint g
      (4 * (i.val : ℝ) + 1 / 2) (4 * (i.val : ℝ) + 5 / 2) t) :=
  radialChord_apply g _ _ (midpoint_a_eq i) t

theorem bChord_apply {g : ℕ} (i : Fin g) (t : unitInterval) :
    bChord i t = projection g (chordPoint g
      (4 * (i.val : ℝ) + 3 / 2) (4 * (i.val : ℝ) + 7 / 2) t) :=
  radialChord_apply g _ _ (midpoint_b_eq i) t

private theorem quotient_eq_or_boundary {g : ℕ} {z w : HandleSeparation.Disc}
    (h : projection g z = projection g w) :
    z = w ∨ ‖(z : ℂ)‖ = 1 ∧ ‖(w : ℂ)‖ = 1 := by
  rcases (HandleSeparation.quotient_eq_iff_closedRelation g z w).mp h with he | he | he
  · exact Or.inl he
  · exact Or.inr (HandleCW.sideRelated_norm_one he)
  · exact Or.inr ⟨HandleCW.vertex_norm_one he.1, HandleCW.vertex_norm_one he.2⟩

private theorem radial_eq_zero {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : (r : ℂ) * z = (s : ℂ) * w) : r = 0 ∧ s = 0 := by
  have hrs : r = s := by
    have hh := congrArg norm he
    simpa only [norm_mul, hz, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, abs_of_nonneg hs] using hh
  subst s
  by_cases hzero : r = 0
  · exact ⟨hzero, hzero⟩
  · exact False.elim (hne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hzero) he))

private theorem chordPoint_parameter_of_norm_one (g : ℕ) (u v : ℝ) (t : unitInterval)
    (h : ‖(chordPoint g u v t : ℂ)‖ = 1) : t.val = 1 / 2 := by
  rw [chordPoint_norm] at h
  split_ifs at h <;> linarith

private theorem chordPoint_quotient_injective (g : ℕ) (u v : ℝ)
    (hne : (boundaryPoint g u : ℂ) ≠ (boundaryPoint g v : ℂ))
    {s t : unitInterval} (hs : s.val < 1) (ht : t.val < 1)
    (he : projection g (chordPoint g u v s) = projection g (chordPoint g u v t)) : s = t := by
  have hn (w : ℝ) : ‖(boundaryPoint g w : ℂ)‖ = 1 := handleBoundaryPoint_norm _
  have hne0 (w : ℝ) : (boundaryPoint g w : ℂ) ≠ 0 := by
    intro hzero
    have hh := hn w
    rw [hzero, norm_zero] at hh
    exact zero_ne_one hh
  apply Subtype.ext
  rcases quotient_eq_or_boundary he with he | ⟨hsn, htn⟩
  · have hh := congrArg Subtype.val he
    by_cases hs' : s.val ≤ 1 / 2 <;> by_cases ht' : t.val ≤ 1 / 2
    · rw [chordPoint_left g u v s hs', chordPoint_left g u v t ht'] at hh
      have hr := Complex.ofReal_injective (mul_right_cancel₀ (hne0 u) hh)
      linarith
    · rw [chordPoint_left g u v s hs', chordPoint_right g u v t (not_le.mp ht')] at hh
      have hr := (radial_eq_zero (hn u) (hn v) hne
        (by linarith [s.property.1]) (by linarith [t.property.2]) hh).2
      linarith
    · rw [chordPoint_right g u v s (not_le.mp hs'), chordPoint_left g u v t ht'] at hh
      have hr := (radial_eq_zero (hn u) (hn v) hne
        (by linarith [t.property.1]) (by linarith [s.property.2]) hh.symm).2
      linarith
    · rw [chordPoint_right g u v s (not_le.mp hs'),
        chordPoint_right g u v t (not_le.mp ht')] at hh
      have hr := Complex.ofReal_injective (mul_right_cancel₀ (hne0 v) hh)
      linarith
  · exact (chordPoint_parameter_of_norm_one g u v s hsn).trans
      (chordPoint_parameter_of_norm_one g u v t htn).symm

/-- Distinct interior clock positions in one handle give distinct actual directions. -/
theorem boundaryPoint_ne_of_offsets {g : ℕ} (i : Fin g) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 4) (hv : v ∈ Ioo (0 : ℝ) 4) (huv : u ≠ v) :
    (boundaryPoint g (4 * (i.val : ℝ) + u) : ℂ) ≠
      (boundaryPoint g (4 * (i.val : ℝ) + v) : ℂ) := by
  intro he
  have hi : (i.val : ℝ) + 1 ≤ g := by exact_mod_cast Nat.succ_le_iff.mpr i.isLt
  have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hh := HandleSeparation.boundaryPoint_clock_injective
    (g := g) (by have := i.isLt; omega)
    (x := 4 * (i.val : ℝ) + u) (y := 4 * (i.val : ℝ) + v)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
    ⟨by linarith [hv.1], by linarith [hv.2]⟩ (Subtype.ext he)
  exact huv (by linarith)

private theorem periodicLoop_simple_of_chord {g : ℕ} (L : Path (center g) (center g))
    (u v : ℝ) (hL : ∀ t, L t = projection g (chordPoint g u v t))
    (hne : (boundaryPoint g u : ℂ) ≠ (boundaryPoint g v : ℂ))
    (s t : ℝ) (hst : periodicLoop L s = periodicLoop L t) :
    ∃ n : ℤ, s = t + n := by
  rw [periodicLoop_fract, periodicLoop_fract, hL, hL] at hst
  have hfrac := congrArg Subtype.val
    (chordPoint_quotient_injective g u v hne (Int.fract_lt_one s) (Int.fract_lt_one t) hst)
  refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
  push_cast
  linarith [Int.self_sub_floor s, Int.self_sub_floor t]

/-- The actual a-chord has exactly its full integer period as parameter identifications. -/
theorem aChord_periodic_simple {g : ℕ} (i : Fin g) (s t : ℝ)
    (hst : periodicLoop (aChord i) s = periodicLoop (aChord i) t) :
    ∃ n : ℤ, s = t + n := by
  exact periodicLoop_simple_of_chord (aChord i) _ _ (aChord_apply i)
    (boundaryPoint_ne_of_offsets i (by norm_num) (by norm_num) (by norm_num)) s t hst

/-- The actual b-chord has exactly its full integer period as parameter identifications. -/
theorem bChord_periodic_simple {g : ℕ} (i : Fin g) (s t : ℝ)
    (hst : periodicLoop (bChord i) s = periodicLoop (bChord i) t) :
    ∃ n : ℤ, s = t + n := by
  exact periodicLoop_simple_of_chord (bChord i) _ _ (bChord_apply i)
    (boundaryPoint_ne_of_offsets i (by norm_num) (by norm_num) (by norm_num)) s t hst

private theorem a_b_midpoint_ne {g : ℕ} (i : Fin g) :
    boundaryImage g (4 * (i.val : ℝ) + 1 / 2) ≠
      boundaryImage g (4 * (i.val : ℝ) + 3 / 2) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ha : HandleSeparation.sidePoint (HandleCW.edgeSide (i, 0)) half =
      boundaryPoint g (4 * (i.val : ℝ) + 1 / 2) := by
    apply congrArg handleBoundaryPoint
    change (((4 * i.val + 0 : ℕ) : ℝ) + 1 / 2) / (4 * (g : ℝ)) = _
    push_cast
    ring
  have hb : HandleSeparation.sidePoint (HandleCW.edgeSide (i, 1)) half =
      boundaryPoint g (4 * (i.val : ℝ) + 3 / 2) := by
    apply congrArg handleBoundaryPoint
    change (((4 * i.val + 1 : ℕ) : ℝ) + 1 / 2) / (4 * (g : ℝ)) = _
    push_cast
    ring
  intro h
  have hh := (HandleCW.edge_core_quotient_fiber (i, 0) (i, 1) half half
    (by norm_num [half]) (by rw [ha, hb]; exact h.symm)).1
  have hj := congrArg (fun d : HandleCW.Edge g => d.2.val) hh
  norm_num at hj

private theorem chordPoint_meet_center (g : ℕ) (u u' v v' : ℝ)
    (hne : ∀ x ∈ ({u, u'} : Set ℝ), ∀ y ∈ ({v, v'} : Set ℝ),
      (boundaryPoint g x : ℂ) ≠ (boundaryPoint g y : ℂ))
    (hmid : boundaryImage g u ≠ boundaryImage g v)
    {s t : unitInterval} (hs : s.val < 1) (ht : t.val < 1)
    (he : projection g (chordPoint g u u' s) = projection g (chordPoint g v v' t)) :
    s.val = 0 ∧ t.val = 0 := by
  have hn (w : ℝ) : ‖(boundaryPoint g w : ℂ)‖ = 1 := handleBoundaryPoint_norm _
  rcases quotient_eq_or_boundary he with hh | ⟨hsn, htn⟩
  · have hv := congrArg Subtype.val hh
    by_cases hs' : s.val ≤ 1 / 2 <;> by_cases ht' : t.val ≤ 1 / 2
    · rw [chordPoint_left g u u' s hs', chordPoint_left g v v' t ht'] at hv
      obtain ⟨hr, hr'⟩ := radial_eq_zero (hn u) (hn v)
        (hne u (by simp) v (by simp)) (by linarith [s.property.1])
        (by linarith [t.property.1]) hv
      constructor <;> linarith
    · rw [chordPoint_left g u u' s hs', chordPoint_right g v v' t (not_le.mp ht')] at hv
      have hr := (radial_eq_zero (hn u) (hn v')
        (hne u (by simp) v' (by simp)) (by linarith [s.property.1])
        (by linarith [t.property.2]) hv).2
      exfalso
      linarith
    · rw [chordPoint_right g u u' s (not_le.mp hs'), chordPoint_left g v v' t ht'] at hv
      have hr := (radial_eq_zero (hn u') (hn v)
        (hne u' (by simp) v (by simp)) (by linarith [s.property.2])
        (by linarith [t.property.1]) hv).1
      exfalso
      linarith
    · rw [chordPoint_right g u u' s (not_le.mp hs'),
        chordPoint_right g v v' t (not_le.mp ht')] at hv
      have hr := (radial_eq_zero (hn u') (hn v')
        (hne u' (by simp) v' (by simp)) (by linarith [s.property.2])
        (by linarith [t.property.2]) hv).1
      exfalso
      linarith
  · have hs' : s = ⟨1 / 2, by norm_num, by norm_num⟩ :=
      Subtype.ext (chordPoint_parameter_of_norm_one g u u' s hsn)
    have ht' : t = ⟨1 / 2, by norm_num, by norm_num⟩ :=
      Subtype.ext (chordPoint_parameter_of_norm_one g v v' t htn)
    rw [hs', ht', chordPoint_midpoint, chordPoint_midpoint] at he
    exact False.elim (hmid he)

/-- The original two chord loops meet only at integer parameters of their common center. -/
theorem aChord_bChord_meet_integer {g : ℕ} (i : Fin g) (s t : ℝ)
    (hst : periodicLoop (aChord i) s = periodicLoop (bChord i) t) :
    (∃ m : ℤ, s = m) ∧ ∃ n : ℤ, t = n := by
  rw [periodicLoop_fract, periodicLoop_fract, aChord_apply, bChord_apply] at hst
  have hne : ∀ x ∈ ({4 * (i.val : ℝ) + 1 / 2, 4 * (i.val : ℝ) + 5 / 2} : Set ℝ),
      ∀ y ∈ ({4 * (i.val : ℝ) + 3 / 2, 4 * (i.val : ℝ) + 7 / 2} : Set ℝ),
      (boundaryPoint g x : ℂ) ≠ (boundaryPoint g y : ℂ) := by
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals exact boundaryPoint_ne_of_offsets i (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hs, ht⟩ := chordPoint_meet_center g _ _ _ _ hne (a_b_midpoint_ne i)
    (Int.fract_lt_one s) (Int.fract_lt_one t) hst
  constructor
  · exact ⟨⌊s⌋, by linarith [Int.floor_add_fract s]⟩
  · exact ⟨⌊t⌋, by linarith [Int.floor_add_fract t]⟩

end LowDimensionalTopology.Geometry.Surfaces.HandleChord
