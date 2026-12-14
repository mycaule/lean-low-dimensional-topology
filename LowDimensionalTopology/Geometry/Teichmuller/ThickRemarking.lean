/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ThickMarkedLengths
public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup

/-! Remarking a thick sequence. The orientation correction uses one fixed
reflection of the reference surface, independent of the sequence index. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian
open Filter

namespace ThickMarking

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (B : HyperbolicSurfaceModel R.toRiemannSurface)
    (m : ℕ → MarkedRiemannSurface.{0, 0} R)

/-- Orbit selection for the original marked targets. The short multiplication
table is chosen before realizing any of the resulting automorphisms. -/
theorem select_orbits (M : ∀ n, HyperbolicSurfaceModel (m n).surface.toRiemannSurface)
    (ρ : ∀ n, deck B.halfPlaneCover ≃* deck (M n).halfPlaneCover)
    {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ n c, δ < (markedLengthSpectrum R hg hgenus (TeichmullerSpace.mk (m n)) c : ℝ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ e : ℕ → MulAut (deck B.halfPlaneCover), ∀ a, ∃ C : ℝ, ∀ n,
        dist UpperHalfPlane.I (ρ (σ n) (e n a) • UpperHalfPlane.I) ≤ C := by
  obtain ⟨D, hD, hdiam⟩ := exists_uniform_closed_genus_thick_halfPlane_lift_bound g hg δ hδ
  have hgen (n : ℕ) : (m n).surface.HasGenus g :=
    ⟨(m n).marking.toHomeomorph.symm.trans (Classical.choice hgenus)⟩
  have hsep := fun n => separated R hg hgenus (m n) (M n) (hs n)
  let A := fun n => orbit (M n) (ρ n) (hdiam _ _ (hgen n) (M n) (hsep n))
  have hsep' (n : ℕ) (a b : deck B.halfPlaneCover) (hne : a ≠ b) :
      δ ≤ dist ((A n).point a) ((A n).point b) := by
    refine hsep n _ _ ?_ (fun h => hne ((A n).injective h))
    exact (deck.proj_smul (ρ n a) _).trans (deck.proj_smul (ρ n b) _).symm
  obtain ⟨σ, hσ, e, he⟩ := CocompactOrbit.exists_subsequence_bounded hD hδ A hsep'
  refine ⟨σ, hσ, e, fun a => ?_⟩
  obtain ⟨C, hC⟩ := he a
  refine ⟨C, fun n => ?_⟩
  have h := hC n
  rw [CocompactOrbit.disp, (A (σ n)).base] at h
  exact h

/-- The fixed deck element associated to this particular circle controls
its images under all the proposed changes of marking. -/
theorem bounded_images (M : ∀ n, HyperbolicSurfaceModel (m n).surface.toRiemannSurface)
    (f : ℕ → X ≃ₜ X) (L : ℕ → ℍ ≃ₜ ℍ)
    (ρ : ∀ n, deck B.halfPlaneCover ≃* deck (M n).halfPlaneCover)
    (hL : ∀ n z, (M n).halfPlaneCover (L n z) =
      (m n).marking.toHomeomorph (f n (B.halfPlaneCover z)))
    (hρ : ∀ n a z, L n (a • z) = ρ n a • L n z)
    (hb : ∀ a, ∃ C : ℝ, ∀ n, dist UpperHalfPlane.I (ρ n a • UpperHalfPlane.I) ≤ C)
    (d : EssentialSimpleCircle X) :
    ∃ C : ℝ, ∀ (n : ℕ) (F : OrientedSurfaceAut R) (c : EssentialSimpleCircle X),
      (d.mapHomeomorph (f n)).1.Homotopic (c.mapHomeomorph F.toHomeomorph).1 →
      (markedLengthSpectrum R hg hgenus
        (MappingClassGroup.mk (F⁻¹) • TeichmullerSpace.mk (m n)) c.freeClass : ℝ) ≤ C := by
  obtain ⟨a, w, hw, ha⟩ := exists_loop_deck R B (circleRepresentativeLoop d.1)
  obtain ⟨C, hC⟩ := hb a
  refine ⟨C, fun n F c hc => ?_⟩
  rw [MappingClassGroup.mk_smul, inv_inv, TeichmullerSpace.precompose_mk]
  let b := (d.mapHomeomorph (f n)).mapHomeomorph (m n).marking.toHomeomorph
  let v : C(unitInterval, ℍ) := (ContinuousMap.ofClass (L n)).comp w
  refine le_trans (marked_length_le_of_lift R hg hgenus
    ((m n).precompose F.smooth F.orientation_preserving) (M n) c b
    (show b.1.Homotopic ((ContinuousMap.ofClass (m n).marking.toHomeomorph).comp
      (c.mapHomeomorph F.toHomeomorph).1) from
        (ContinuousMap.Homotopic.refl _).comp hc) (ρ n a) v ?_ ?_) (hC n)
  · intro t
    exact (hL n (w t)).trans (congrArg (fun x => (m n).marking.toHomeomorph (f n x)) (hw t))
  · change L n (w 1) = ρ n a • L n (w 0)
    rw [ha, hρ]

/-- A single subsequence and one actual sequence of positive smooth
mapping classes suffice for every unoriented simple class simultaneously. -/
theorem bounded_spectra
    (hreal : ∀ e : MulAut (deck B.halfPlaneCover), ∃ (f : X ≃ₜ X) (K : ℍ ≃ₜ ℍ),
      (∀ z, B.halfPlaneCover (K z) = f (B.halfPlaneCover z)) ∧
      ∀ a z, K (a • z) = e a • K z)
    {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ n c, δ < (markedLengthSpectrum R hg hgenus (TeichmullerSpace.mk (m n)) c : ℝ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ χ : ℕ → MappingClassGroup R,
      ∀ c, ∃ C : ℝ, ∀ n, (markedLengthSpectrum R hg hgenus
        (χ n • TeichmullerSpace.mk (m (σ n))) c : ℝ) ∈ Icc δ C := by
  let M := fun n => (m n).geodesicLengthModel R hg hgenus
  choose L ρ hL hρ using fun n => exists_deck_transport B (M n) (m n).marking.toHomeomorph
  obtain ⟨σ, hσ, e, hb⟩ := select_orbits R hg hgenus B m M ρ hδ hs
  choose f K hK he using fun n => hreal (e n)
  have hbound := bounded_images R hg hgenus B (fun n => m (σ n)) (fun n => M (σ n)) f
    (fun n => (K n).trans (L (σ n))) (fun n => (e n).trans (ρ (σ n)))
    (fun n z => (hL _ _).trans (congrArg (m (σ n)).marking.toHomeomorph (hK n z)))
    (fun n a z => (congrArg (L (σ n)) (he n a z)).trans (hρ _ _ _)) hb
  obtain ⟨J, hJ⟩ := R.exists_orientation_reversing_homeomorph (by omega : 0 < g) hgenus
  choose G hG hF using fun n => exists_positive_smooth_in_original_or_reflected_homotopy_class
    R R (Nat.lt_of_succ_le hg) hgenus (f n) J hJ
  let F : ℕ → OrientedSurfaceAut R := fun n => ⟨G n, hG n⟩
  refine ⟨σ, hσ, fun n => MappingClassGroup.mk (F n)⁻¹, fun c => ?_⟩
  obtain ⟨d, rfl⟩ := Quotient.exists_rep c
  obtain ⟨C, hC⟩ := hbound d
  obtain ⟨D, hD⟩ := hbound (d.mapHomeomorph J)
  refine ⟨max C D, fun n => ⟨?_, ?_⟩⟩
  · rw [MappingClassGroup.mk_smul, inv_inv, TeichmullerSpace.precompose_mk]
    exact (hs (σ n) (d.mapHomeomorph (F n).toHomeomorph).freeClass).le
  · rcases hF n with h | h
    · exact (hC n (F n) d (h.comp (ContinuousMap.Homotopic.refl d.1))).trans (le_max_left _ _)
    · have hd := h.comp (ContinuousMap.Homotopic.refl d.1)
      exact (hD n (F n) d hd).trans (le_max_right _ _)

end ThickMarking

end LowDimensionalTopology.Geometry.Teichmuller
