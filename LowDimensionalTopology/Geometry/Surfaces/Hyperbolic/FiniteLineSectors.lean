module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HalfPlanes
public import Mathlib.Data.Fintype.Pi

/-! Finite actual geodesic line arrangements have finite convex local sectors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A native ball cut by finitely many complete geodesics is the union of
finitely many bounded open convex sectors. Crossings and empty sectors are allowed. -/
theorem finite_line_sectors_in_ball
    (W : Finset HalfPlaneLine) (u : ℍ) (r : ℝ) :
    ∃ F : Finset (Set ℍ),
      (∀ S ∈ F, IsOpen S ∧ HConvex S ∧ S ⊆ Metric.ball u r) ∧
      (⋃ S ∈ F, S) = Metric.ball u r \ (⋃ L ∈ (W : Set HalfPlaneLine), L.carrier) := by
  classical
  choose a t _ha hline using fun L : W => L.val.toDiscLine.exists_klein_linear_equation
  let side (L : W) (b : Bool) : Set ℍ :=
    halfPlaneToDisc ⁻¹' (if b then discKleinCutLt (a L) (t L) else discKleinCutGt (a L) (t L))
  have hside (L : W) (b : Bool) : IsOpen (side L b) ∧ HConvex (side L b) := by
    have hopenLt : IsOpen (discKleinCutLt (a L) (t L)) :=
      isOpen_lt (continuous_const.inner continuous_kleinCoordinate) continuous_const
    have hopenGt : IsOpen (discKleinCutGt (a L) (t L)) :=
      isOpen_lt continuous_const (continuous_const.inner continuous_kleinCoordinate)
    constructor
    · cases b
      · exact hopenGt.preimage cayleyHomeomorph.continuous
      · exact hopenLt.preimage cayleyHomeomorph.continuous
    · apply (hConvex_iff_cayley_discHConvex _).mpr
      change DiscHConvex (cayleyHomeomorph ''
        (cayleyHomeomorph ⁻¹' (if b then _ else _)))
      rw [cayleyHomeomorph.image_preimage]
      cases b
      · exact discKleinCutGt_hConvex _ _
      · exact discKleinCutLt_hConvex _ _
  have hline' (L : W) (z : ℍ) :
      z ∈ L.val.carrier ↔ inner ℝ (a L) (kleinCoordinate (halfPlaneToDisc z)) = t L := by
    have hmem : halfPlaneToDisc z ∈ L.val.toDiscLine.carrier ↔ z ∈ L.val.carrier := by
      rw [HalfPlaneLine.toDiscLine_carrier, HalfPlaneLine.discCarrier_eq_cayley_image]
      exact cayleyHomeomorph.injective.mem_set_image
    exact hmem.symm.trans (hline L (halfPlaneToDisc z))
  let sector (σ : W → Bool) : Set ℍ := Metric.ball u r ∩ ⋂ L : W, side L (σ L)
  let F := Finset.univ.image sector
  refine ⟨F, ?_, ?_⟩
  · intro S hS
    obtain ⟨σ, _hσ, rfl⟩ := Finset.mem_image.mp hS
    refine ⟨Metric.isOpen_ball.inter (isOpen_iInter_of_finite (fun L => (hside L (σ L)).1)), ?_, inter_subset_left⟩
    intro x hx y hy z hz
    exact ⟨hConvex_metric_ball u r x hx.1 y hy.1 hz,
      mem_iInter.mpr (fun L => (hside L (σ L)).2 x (mem_iInter.mp hx.2 L)
        y (mem_iInter.mp hy.2 L) hz)⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.mp hz
      obtain ⟨σ, _hσ, rfl⟩ := Finset.mem_image.mp hS
      refine ⟨hzS.1, ?_⟩
      intro hwall
      obtain ⟨L, hL, hzL⟩ := mem_iUnion₂.mp hwall
      let l : W := ⟨L, hL⟩
      have hcut := mem_iInter.mp hzS.2 l
      have he := (hline' l z).mp hzL
      cases hσ : σ l <;> simp only [side, hσ, Bool.false_eq_true,
        ite_false, ite_true, mem_preimage, discKleinCutGt, discKleinCutLt,
        mem_ofPred_eq] at hcut <;> linarith
    · rintro ⟨hzB, hzW⟩
      let σ : W → Bool := fun L => decide (inner ℝ (a L) (kleinCoordinate (halfPlaneToDisc z)) < t L)
      refine mem_iUnion₂.mpr ⟨sector σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, hzB, ?_⟩
      apply mem_iInter.mpr
      intro L
      have hne : inner ℝ (a L) (kleinCoordinate (halfPlaneToDisc z)) ≠ t L := by
        intro he
        exact hzW (mem_iUnion₂.mpr ⟨L.val, L.property, (hline' L z).mpr he⟩)
      by_cases hlt : inner ℝ (a L) (kleinCoordinate (halfPlaneToDisc z)) < t L
      · simp only [side, σ, hlt, decide_true, ite_true, mem_preimage,
          discKleinCutLt, mem_ofPred_eq]
      · have hgt := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        simpa only [side, σ, hlt, decide_false, Bool.false_eq_true,
          ite_false, mem_preimage, discKleinCutGt, mem_ofPred_eq] using hgt

end LowDimensionalTopology.Geometry.Surfaces
