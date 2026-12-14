/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNClosedKernelShortestSeamTransport

/-! The actual selected feet of a complete target FN realization are
the images of the source selected feet under its closed-kernel covering
isometries. All original copy labels and seam clocks are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
variable {g : ℕ} {inc : OriginalFNCuffIncidence g}
variable (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
variable (F : ∀ a, closure (D.pants a).kernel ≃ₜ closure (E.pants a).kernel)
variable (f h : Fin (2 * g - 2) → ℍ → ℍ)
variable (hf : ∀ a, Isometry (f a)) (hh : ∀ a, Isometry (h a))
variable (hforward : ∀ a z (hz : (D.pants a).model.halfPlaneCover z ∈ closure (D.pants a).kernel),
  (E.pants a).model.halfPlaneCover (f a z) = (F a ⟨(D.pants a).model.halfPlaneCover z, hz⟩).val)
variable (hback : ∀ a z (hz : (E.pants a).model.halfPlaneCover z ∈ closure (E.pants a).kernel),
  (D.pants a).model.halfPlaneCover (h a z) = ((F a).symm ⟨(E.pants a).model.halfPlaneCover z, hz⟩).val)
variable (hlabel : ∀ a i, (fun x : closure (D.pants a).kernel => (F a x).val) ''
  {x : closure (D.pants a).kernel | x.val ∈ range ((D.pants a).cuff i).curve} =
    range ((E.pants a).cuff i).curve)

include hf hh hforward hback hlabel in
/-- The actual selected start point in each specified intrinsic copy is
transported by the given closed-kernel map, using ALL-rectifiable minima. -/
theorem OriginalFNRealization.seam_start_eq_of_closed_kernel_covering_isometries
    (s : Fin (3 * g - 3) × Fin 2) :
    F (inc.copy s).1
      ⟨(D.seam s).curve 0, D.seam_closed s (mem_range_self (0 : I))⟩ =
        ⟨(E.seam s).curve 0, E.seam_closed s (mem_range_self (0 : I))⟩ := by
  let a := (inc.copy s).1
  have he := (D.pants a).shortest_c1_seam_endpoints_eq_of_closed_kernel_covering_isometries
    (E.pants a) (F a) (f a) (h a) (hf a) (hh a) (hforward a) (hback a) (hlabel a)
    (inc.copy s).2 (inc.other s) (inc.other_ne s).symm (D.seam s) (E.seam s)
    (D.seam_closed s) (D.seam_start s) (D.seam_end s) (E.seam_start s) (E.seam_end s)
    (D.seam_minimal s) (E.seam_minimal s)
  exact Subtype.ext he.1

include hf hh hforward hback hlabel in
/-- The selected global target foot is the projection of the actual
closed-kernel image of the original selected intrinsic foot. -/
theorem OriginalFNRealization.foot_value_eq_of_closed_kernel_covering_isometries
    (s : Fin (3 * g - 3) × Fin 2) :
    (E.foot s).val = (E.pants (inc.copy s).1).projection
      (F (inc.copy s).1 ⟨(D.seam s).curve 0, D.seam_closed s (mem_range_self (0 : I))⟩).val := by
  have he := D.seam_start_eq_of_closed_kernel_covering_isometries E F f h hf hh
    hforward hback hlabel s
  change (E.pants (inc.copy s).1).projection ((E.seam s).curve 0) = _
  exact congrArg (fun x : closure (E.pants (inc.copy s).1).kernel =>
    (E.pants (inc.copy s).1).projection x.val) he.symm

end LowDimensionalTopology.Geometry.Teichmuller
