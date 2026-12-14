/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local pants tiling of The PaperLib contributors,
google-deepmind/formal-papers commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsIntrinsicCuffs

/-! The literal projected open standard component is homeomorphic to
the open kernel of the actual exact-stabilizer quotient. The map is the
real intermediate covering; its injectivity follows from the actual
disjoint lifted interiors, including self-gluing cases.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.PantsDecomposition

variable {g : ℕ} (hg : 2 ≤ g)
local notation "P" => standardPantsDecomposition hg
local notation "π" => hyperbolicSurfaceProj hg

/-- The actual intermediate projection from the exact pants-stabilizer
quotient to the ambient standard closed surface. -/
def paperLibStandardPantsOrbitProjection (p : Fin (2 * g - 3 + 1)) :
    (P).PantsOrbitSpace p → HyperbolicSurface hg :=
  Quotient.lift π fun _ _ ⟨γ, hγ⟩ => Quotient.sound ⟨γ.val, hγ⟩

theorem paperLibStandardPantsOrbitProjection_square
    (p : Fin (2 * g - 3 + 1)) (z : ℍ) :
    paperLibStandardPantsOrbitProjection hg p ((P).pantsOrbitProj p z) = π z := rfl

theorem paperLibStandardPantsOrbitProjection_continuous
    (p : Fin (2 * g - 3 + 1)) :
    Continuous (paperLibStandardPantsOrbitProjection hg p) :=
  (hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous.quotient_lift _

theorem paperLibStandardPantsOrbitProjection_isOpenMap
    (p : Fin (2 * g - 3 + 1)) :
    IsOpenMap (paperLibStandardPantsOrbitProjection hg p) := by
  intro S hS
  have he : paperLibStandardPantsOrbitProjection hg p '' S =
      π '' ((P).pantsOrbitProj p ⁻¹' S) := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
      exact ⟨z, hx, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(P).pantsOrbitProj p z, hz, rfl⟩
  rw [he]
  exact (hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap.isOpenMap _
    (hS.preimage ((P).continuous_pantsOrbitProj p))

/-- The actual intermediate projection sends the entire open kernel onto
the prescribed literal ambient standard component. -/
theorem paperLibStandardPantsOrbitProjection_kernel_image
    (p : Fin (2 * g - 3 + 1)) :
    paperLibStandardPantsOrbitProjection hg p '' (P).pantsOrbitKernel p =
      paperLibStandardPantsComponent hg p := by
  rw [pantsOrbitKernel, image_image]
  rfl

/-- The full intrinsic open kernel is homeomorphic to the actual ambient
complement component. Its boundary circles need not have distinct ambient images. -/
def paperLibStandardPantsIntrinsicComponentHomeomorph
    (p : Fin (2 * g - 3 + 1)) :
    (P).pantsOrbitKernel p ≃ₜ paperLibStandardPantsComponent hg p := by
  let f : (P).pantsOrbitKernel p → paperLibStandardPantsComponent hg p :=
    fun x => ⟨paperLibStandardPantsOrbitProjection hg p x.val, by
      rw [← paperLibStandardPantsOrbitProjection_kernel_image hg p]
      exact mem_image_of_mem _ x.property⟩
  have hcont : Continuous f :=
    ((paperLibStandardPantsOrbitProjection_continuous hg p).comp
      continuous_subtype_val).subtype_mk _
  have hopen : IsOpenMap f :=
    ((paperLibStandardPantsOrbitProjection_isOpenMap hg p).comp
      ((P).isOpen_pantsOrbitKernel p).isOpenMap_subtype_val).subtype_mk _
  have hinj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    apply Subtype.ext
    have he : π u = π v := congrArg Subtype.val hxy
    obtain ⟨γ, hγ⟩ := Quotient.eq''.mp he
    change (γ : PSL(2, ℝ)) • v = u at hγ
    have hmeet : (interior ((1 : PSL(2, ℝ)) • (P).pantsCover p) ∩
        interior ((γ : PSL(2, ℝ)) • (P).pantsCover p)).Nonempty := by
      refine ⟨u, by simpa only [one_smul] using hu, ?_⟩
      rw [← smul_interior_eq]
      exact ⟨v, hv, hγ⟩
    have hmem : γ ∈ (P).pantsSubgroup p := by
      simpa only [inv_one, one_mul] using
        ((P).eq_of_inter_interior_smul_pantsCover (γ₁ := 1) (γ₂ := γ) hmeet).2
    exact Quotient.sound ⟨⟨γ, hmem⟩, hγ⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨⟨(P).pantsOrbitProj p u, ⟨u, hu, rfl⟩⟩, rfl⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

/-- The homeomorphism retains the literal ambient quotient projection. -/
theorem paperLibStandardPantsIntrinsicComponentHomeomorph_apply
    (p : Fin (2 * g - 3 + 1)) (x : (P).pantsOrbitKernel p) :
    (paperLibStandardPantsIntrinsicComponentHomeomorph hg p x).val =
      paperLibStandardPantsOrbitProjection hg p x.val := rfl

end LowDimensionalTopology.Geometry.Teichmuller
