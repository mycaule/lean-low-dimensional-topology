module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordTracking
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandlePunctureCover

/-!
# The native interior chart for the handle chords

The established polygon-interior homeomorphism supplies an actual complex
chart, retaining every interior radial point of the original closed disc.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Surfaces.HandleChord
open HandlePresentation HandlePuncture

/-- The literal interior disc of the native quotient is a complex chart. -/
theorem exists_center_chart (g : ℕ) :
    ∃ e : OpenPartialHomeomorph (PolygonQuotient g) ℂ,
      e.target = ball (0 : ℂ) 1 ∧
      (∀ z : HandleSeparation.Disc, ‖(z : ℂ)‖ < 1 →
        projection g z ∈ e.source ∧ e (projection g z) = (z : ℂ)) ∧
      ∀ q ∈ e.source, ∃ z : HandleSeparation.Disc,
        ‖(z : ℂ)‖ < 1 ∧ q = projection g z := by
  let h := smallDiscHomeomorphBall g (le_rfl : (1 : ℝ) ≤ 1)
  let j : ball (0 : ℂ) 1 → PolygonQuotient g := fun z => (h.symm z).val
  have hj : IsOpenEmbedding j :=
    (isOpen_smallDisc g (le_rfl : (1 : ℝ) ≤ 1)).isOpenEmbedding_subtypeVal.comp
      h.symm.isOpenEmbedding
  have hco : IsOpenEmbedding (Subtype.val : ball (0 : ℂ) 1 → ℂ) :=
    isOpen_ball.isOpenEmbedding_subtypeVal
  let : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  let p := hj.toOpenPartialHomeomorph
  let q := hco.toOpenPartialHomeomorph
  have hpt : p.symm.target = univ := by simp [p]
  have hps : p.symm.source = range j := by simp [p]
  have hqs : q.source = univ := by simp [q]
  have hqt : q.target = ball (0 : ℂ) 1 := by
    ext z
    simp [q]
  refine ⟨p.symm.trans q, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, hpt, hqt]
    simp
  · intro z hz
    let zB : ball (0 : ℂ) 1 := ⟨z.val, mem_ball_zero_iff.mpr hz⟩
    have hjz : j zB = projection g z := rfl
    have hpinv : p.symm (projection g z) = zB := by
      rw [← hjz]
      exact hj.toOpenPartialHomeomorph_left_inv j (x := zB)
    have hpmem : projection g z ∈ p.symm.source := by
      rw [hps]
      exact ⟨zB, hjz⟩
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, hqs]
      exact ⟨hpmem, mem_univ _⟩
    · change q (p.symm (projection g z)) = (z : ℂ)
      rw [hpinv]
      rfl
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    have hxp := hx.1
    rw [hps] at hxp
    obtain ⟨z, rfl⟩ := hxp
    exact ⟨ballToDisc (le_rfl : (1 : ℝ) ≤ 1) z,
      mem_ball_zero_iff.mp z.property, rfl⟩

/-- Chart membership of an original disc point is exactly strict interior membership. -/
theorem center_chart_source_iff {g : ℕ}
    (e : OpenPartialHomeomorph (PolygonQuotient g) ℂ)
    (he : ∀ z : HandleSeparation.Disc, ‖(z : ℂ)‖ < 1 →
      projection g z ∈ e.source ∧ e (projection g z) = (z : ℂ))
    (hsrc : ∀ q ∈ e.source, ∃ z : HandleSeparation.Disc,
      ‖(z : ℂ)‖ < 1 ∧ q = projection g z)
    (z : HandleSeparation.Disc) : projection g z ∈ e.source ↔ ‖(z : ℂ)‖ < 1 := by
  constructor
  · intro hz
    obtain ⟨w, hw, heq⟩ := hsrc _ hz
    have hzw : z = w := HandleCW.quotient_interior_fiber_singleton hw heq
    simpa only [hzw] using hw
  · intro hz
    exact (he z hz).1

end LowDimensionalTopology.Geometry.Surfaces.HandleChord
