/-
Released under Apache 2.0 license as described in the file LICENSE.

Uses the PaperLib contributors' ambient straightening theorem through the
project's original free-class bridge. Source: google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientHomeomorphTransport
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerMulticurveStraightening

/-! Straighten an actual annular core in its original free class while
retaining the homotopy class of the entire ambient full turn. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- Two actual essential circles in the same original free class are
matched by a homeomorphism homotopic to the identity. -/
theorem exists_homotopic_id_homeomorph_matching_circle
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (c d : EssentialSimpleCircle X) (hclass : c.freeClass = d.freeClass) :
    ∃ e : X ≃ₜ X, ContinuousMap.Homotopic (ContinuousMap.ofClass e) (ContinuousMap.id X) ∧
      e '' range c.val = range d.val := by
  let := R.t2Space
  let E := originalHomeomorphPaperLibGeodesicSurface R hg hR
  obtain ⟨Φ, hΦ⟩ := PaperLibBaer.exists_ambientIsotopy_matching_finite_family hg E 1
    (fun _ => c) (fun _ => d)
    (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
    (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
    (by intro i j _; exact Subsingleton.elim i j) (fun _ => hclass)
  refine ⟨Φ.finalHomeomorph, ?_, hΦ 0⟩
  exact (Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup
    (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, rfl⟩)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Moving an annulus's core to any prescribed actual circle in the same
free class preserves the full ambient twist's homotopy class. -/
theorem exists_dehn_annulus_straightening
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (c d : EssentialSimpleCircle X)
    (hcore : range (fun z => A (z, a)) = range c.val)
    (hclass : c.freeClass = d.freeClass) :
    ∃ (B : Circle × I → X) (hB : Topology.IsClosedEmbedding B)
      (hBo : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})),
      range (fun z => B (z, a)) = range d.val ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph B hB hBo))
        (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo)) := by
  obtain ⟨e, he, htrace⟩ := exists_homotopic_id_homeomorph_matching_circle R hg hR c d hclass
  let B := e ∘ A
  have hB : Topology.IsClosedEmbedding B := e.isClosedEmbedding.comp hA
  have hBo : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
    change IsOpen ((e ∘ A) '' _)
    rw [image_comp]
    exact e.isOpenMap _ hAo
  refine ⟨B, hB, hBo, ?_, ?_⟩
  · change range (e ∘ fun z => A (z, a)) = _
    rw [range_comp, hcore, htrace]
  · have hconj := homeomorph_conjugate_homotopic_of_homotopic_id
      (dehnAmbientHomeomorph A hA hAo) e he
    have hmap : dehnAmbientHomeomorph B hB hBo =
        ((e.symm.trans (dehnAmbientHomeomorph A hA hAo)).trans e) := by
      ext x
      change dehnAmbientHomeomorph (e ∘ A) hB hBo x =
        e (dehnAmbientHomeomorph A hA hAo (e.symm x))
      simpa only [e.apply_symm_apply] using
        dehnAmbientHomeomorph_comp_homeomorph A hA hAo e hB hBo (e.symm x)
    rw [hmap]
    exact hconj

end LowDimensionalTopology.Geometry.Surfaces
