module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsTwoNativeSides
public import Mathlib.Data.Set.Card

/-! At most two genuine native chambers meet a regular point of a finite cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A cut containing a whole native line and agreeing with it near one
point has at most two adjacent actual chambers there. Agreement is genuinely
local; the same line may meet other cut lines elsewhere. -/
theorem encard_nativeCutAdjacentComponents_le_two_of_line_germ
    (K : Set ℍ) (l : HalfPlaneLine) (hlK : l.carrier ⊆ K)
    (u : ℍ) (O : Set ℍ) (hO : IsOpen O) (huO : u ∈ O)
    (hOK : O ∩ K = O ∩ l.carrier) :
    (nativeCutAdjacentComponents K u).encard ≤ 2 := by
  classical
  obtain ⟨m, t, _hm, hline⟩ := l.klein_affine_equation
  let f : ℍ → ℝ := fun w => inner ℝ m (halfPlaneKleinCoordinate w)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds huO)
  let B := Metric.ball u r
  let S (b : Bool) : Set ℍ := if b then {w | f w < t} else {w | t < f w}
  have hS (b : Bool) : HConvex (S b) := by
    apply (hConvex_iff_cayley_discHConvex _).mpr
    cases b
    · change DiscHConvex (cayleyHomeomorph '' (cayleyHomeomorph ⁻¹' discKleinCutGt m t))
      rw [cayleyHomeomorph.image_preimage]
      exact discKleinCutGt_hConvex _ _
    · change DiscHConvex (cayleyHomeomorph '' (cayleyHomeomorph ⁻¹' discKleinCutLt m t))
      rw [cayleyHomeomorph.image_preimage]
      exact discKleinCutLt_hConvex _ _
  let A (b : Bool) := B ∩ S b
  have hA (b : Bool) : IsPreconnected (A b) := HConvex.isPreconnected (by
    intro x hx y hy w hw
    exact ⟨hConvex_metric_ball u r x hx.1 y hy.1 hw, hS b x hx.2 y hy.2 hw⟩)
  have hAK (b : Bool) : A b ⊆ Kᶜ := by
    intro w hw hwK
    have hwl := ((Set.ext_iff.mp hOK w).mp ⟨hrO hw.1, hwK⟩).2
    have he : f w = t := (hline w).mp hwl
    cases b with
    | false => exact (show t < f w from hw.2).ne' he
    | true => exact (show f w < t from hw.2).ne he
  have hcand (b : Bool) : ∃ C : Set ℍ,
      ∀ w ∈ A b, C = connectedComponentIn Kᶜ w := by
    by_cases hne : (A b).Nonempty
    · obtain ⟨v, hv⟩ := hne
      refine ⟨connectedComponentIn Kᶜ v, ?_⟩
      intro w hw
      exact connectedComponentIn_eq ((hA b).subset_connectedComponentIn hv (hAK b) hw)
    · exact ⟨∅, fun w hw => (hne ⟨w, hw⟩).elim⟩
  choose candidate hcandidate using hcand
  have hsub : nativeCutAdjacentComponents K u ⊆ {candidate false, candidate true} := by
    rintro C ⟨v, hv, hvC, huC⟩
    obtain ⟨w, hwB, hwC⟩ := mem_closure_iff.mp huC B Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hwK : w ∈ Kᶜ := connectedComponentIn_subset Kᶜ v (hvC.symm ▸ hwC)
    have hne : f w ≠ t := fun he => hwK (hlK ((hline w).mpr he))
    have hCw : C = connectedComponentIn Kᶜ w :=
      hvC.symm.trans (connectedComponentIn_eq (hvC.symm ▸ hwC))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr (hCw.trans (hcandidate true w ⟨hwB, hlt⟩).symm)
    · exact Or.inl (hCw.trans (hcandidate false w ⟨hwB, hgt⟩).symm)
  apply (Set.encard_mono hsub).trans
  by_cases he : candidate false = candidate true
  · simp only [he, Set.pair_eq_singleton, Set.encard_singleton]
    norm_num
  · exact (Set.encard_pair he).le

end LowDimensionalTopology.Geometry.Surfaces
