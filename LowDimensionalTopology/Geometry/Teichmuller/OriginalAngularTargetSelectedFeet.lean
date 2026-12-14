/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularClosedKernelIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNClosedKernelFootTransport

/-! The native isometry of the actual corrected source pants produces
its exact target selected feet. Native own-model comparisons and inverse
squares are constructed from the actual ambient isometry; no target-foot
or shortest-image certificate is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Every target selected foot is the original marking of the actual
corrected source selected foot, for the SAME completed correction in each
piece. Actual native squares, ALL-shortest images, and endpoint uniqueness
are all supplied inside the proof. -/
theorem OriginalFNRealization.target_foot_eq_corrected_source_foot
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (m : X ≃ₜ Y)
    (H : ∀ a, closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel)
    (hHopen : ∀ a y, (H a y).val ∈ (D.pants a).kernel ↔ y.val ∈ (D.pants a).kernel)
    (hHcuff : ∀ a i y, (H a y).val ∈ range ((D.pants a).cuff i).curve ↔
      y.val ∈ range ((D.pants a).cuff i).curve)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hproj : ∀ a y, (E.pants a).projection (F a y) = m ((D.pants a).projection y))
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (A : Fin (2 * g - 2) → Deck)
    (hA : ∀ a z, (D.pants a).model.halfPlaneCover z ∈ closure (D.pants a).kernel →
      N.halfPlaneCover (A a • z) = correctedPantsCoverMap (D.pants a) (H a) m z)
    (s : Fin (3 * g - 3) × Fin 2) :
    (E.foot s).val = m ((D.pants (inc.copy s).1).projection
      (H (inc.copy s).1 ⟨(D.seam s).curve 0, D.seam_closed s (mem_range_self (0 : I))⟩).val) := by
  let J := fun a => correctedKernelHomeomorph (D.pants a) (E.pants a) (H a) (F a) (hK a)
  have hex (a : Fin (2 * g - 2)) := exists_corrected_kernel_native_isometry
    (D.pants a) (E.pants a) (H a) (hHopen a) (F a) (hK a) m (hproj a) (A a) (hA a)
  choose B hB hBi using hex
  have hJlabel (a : Fin (2 * g - 2)) (i : Fin 3) :
      (fun x : closure (D.pants a).kernel => (J a x).val) ''
        {x : closure (D.pants a).kernel | x.val ∈ range ((D.pants a).cuff i).curve} =
          range ((E.pants a).cuff i).curve :=
    correctedKernelHomeomorph_cuff_image (D.pants a) (E.pants a) (H a) (F a) (hK a)
      (hHcuff a) (hlabel a) i
  have he := D.foot_value_eq_of_closed_kernel_covering_isometries E J
    (fun a z => B a • z) (fun a z => (B a)⁻¹ • z)
    (fun a => isometry_smul ℍ (B a)) (fun a => isometry_smul ℍ (B a)⁻¹) hB hBi hJlabel s
  rw [he]
  change (E.pants (inc.copy s).1).projection
    (F (inc.copy s).1
      (H (inc.copy s).1 ⟨(D.seam s).curve 0, D.seam_closed s (mem_range_self (0 : I))⟩).val) = _
  exact hproj _ _

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
