/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNDescendedPantsMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsLocalReflectionOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicProjectionUniqueness

/-! Actual corrected self-comparisons of the original closed reference
pants descend to a global homeomorphism preserving every original cuff
trace. The original pointwise projection formula is retained for the
local reflection orientation test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)

/-- On the actual open intrinsic kernel, the original projection is an
open embedding into the unchanged original reference surface. -/
theorem OriginalFNIntrinsicPants.projection_openKernel_isOpenEmbedding
    {C : Set X} {cuff : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C cuff) :
    IsOpenEmbedding (fun z : P.kernel => P.projection z.val) := by
  have hc : (P.projection : P.Extension → X) = pantsNielsenExtensionProjection M C P.seed :=
    funext P.projection_eq_canonical
  have hlh : IsLocalHomeomorph (P.projection : P.Extension → X) := by
    rw [hc]
    exact pantsNielsenExtensionProjection_isLocalHomeomorph M C P.seed
  have hk := P.kernel_isHyperbolicPairOfPants.1
  have h := hlh.comp hk.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨h.continuous, fun z w he => Subtype.ext (P.projection_injOn_kernel z.property w.property he), h.isOpenMap⟩

variable (E : ∀ a, closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel)
    (b : ∀ s : Fin (3 * g - 3) × Fin 2,
      range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2) ≃ₜ
        range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2))
    (hEb : ∀ s z, E (inc.copy s).1 z.val = (b s z).val)
    (hpair : ∀ j z, b (j, 1) (D.referenceCoreBoundaryMap j z) =
      D.referenceCoreBoundaryMap j (b (j, 0) z))

/-- The actual reference closed-piece self-maps descend on the literal
reference quotient and hence on its unchanged original carrier. -/
def OriginalFNRealization.referenceClosedPantsHomeomorph : X ≃ₜ X :=
  (D.descendedClosedPantsMarking (fun a => (D.pants a).riemannSurface)
    (fun a => (D.pants a).model) (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
    D.reference_cuff_trace (fun a => (D.pants a).simple) D.reference_cuffs_disjoint
    D.referenceCuffBoundaryMap E b hEb hpair).trans D.referenceFinitePantsReconstructionHomeomorph

set_option backward.isDefEq.respectTransparency false in
theorem OriginalFNRealization.referenceClosedPantsHomeomorph_projection
    (a : Fin (2 * g - 2)) (z : closure (D.pants a).kernel) :
    D.referenceClosedPantsHomeomorph E b hEb hpair ((D.pants a).projection z.val) =
      (D.pants a).projection (E a z).val := by
  change D.referenceFinitePantsReconstructionHomeomorph
    (D.descendedClosedPantsMarking (fun a => (D.pants a).riemannSurface)
      (fun a => (D.pants a).model) (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
      D.reference_cuff_trace (fun a => (D.pants a).simple) D.reference_cuffs_disjoint
      D.referenceCuffBoundaryMap E b hEb hpair ((D.pants a).projection z.val)) = _
  rw [D.descendedClosedPantsMarking_projection]
  exact D.referenceFinitePantsReconstructionHomeomorph_mk ⟨a, E a z⟩

/-- Each original global cuff retains its entire trace under the actual
global map. No curve permutation or orientation assertion is hidden. -/
theorem OriginalFNRealization.referenceClosedPantsHomeomorph_cuff_image
    (j : Fin (3 * g - 3)) :
    D.referenceClosedPantsHomeomorph E b hEb hpair '' range (D.cuff j).curve = range (D.cuff j).curve := by
  let C := D.referenceCoreCuffGlobalHomeomorph (j, 0)
  let B := C.symm.trans ((b (j, 0)).trans C)
  have hpoint (x : range (D.cuff j).curve) :
      D.referenceClosedPantsHomeomorph E b hEb hpair x.val = (B x).val := by
    let z := C.symm x
    have hp : (D.pants (inc.copy (j, 0)).1).projection z.val.val = x.val := by
      rw [← D.referenceCoreCuffGlobalHomeomorph_val (j, 0) z]
      exact congrArg Subtype.val (C.apply_symm_apply x)
    rw [← hp, D.referenceClosedPantsHomeomorph_projection, hEb]
    exact (D.referenceCoreCuffGlobalHomeomorph_val (j, 0) (b (j, 0) z)).symm
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hpoint ⟨x, hx⟩]
    exact (B ⟨x, hx⟩).property
  · intro hy
    refine ⟨(B.symm ⟨y, hy⟩).val, (B.symm ⟨y, hy⟩).property, ?_⟩
    rw [hpoint, B.apply_symm_apply]

end LowDimensionalTopology.Geometry.Teichmuller
