/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularIntrinsicCoverIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalClosedKernelInverseIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicHomeomorphicTransport

/-! The actual completed source correction and original topological
target comparison produce one homeomorphism of the true closed kernels.
Its native isometry squares hold in both directions on every complete
kernel lift, with the original marking and cuff labels retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {T : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel T.toRiemannSurface}
    {C : Set X} {V : Set Y}
    {cq : Fin 3 → OriginalClosedGeodesic M} {cr : Fin 3 → OriginalClosedGeodesic N}

/-- Restrict the original topological comparison after the same genuine
source correction; this definition makes no smoothness assertion. -/
def correctedKernelHomeomorph (P : OriginalFNIntrinsicPants M C cq)
    (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension)
    (hK : F '' P.kernel = E.kernel) : closure P.kernel ≃ₜ closure E.kernel :=
  H.trans ((F.image (closure P.kernel)).trans
    (Homeomorph.setCongr ((F.image_closure P.kernel).trans (congrArg closure hK))))

theorem correctedKernelHomeomorph_val (P : OriginalFNIntrinsicPants M C cq)
    (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension)
    (hK : F '' P.kernel = E.kernel) (y : closure P.kernel) :
    (correctedKernelHomeomorph P E H F hK y).val = F (H y).val := rfl

theorem correctedKernelHomeomorph_open_iff (P : OriginalFNIntrinsicPants M C cq)
    (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension)
    (hK : F '' P.kernel = E.kernel)
    (hH : ∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) (y : closure P.kernel) :
    (correctedKernelHomeomorph P E H F hK y).val ∈ E.kernel ↔ y.val ∈ P.kernel := by
  rw [correctedKernelHomeomorph_val, ← hK]
  exact F.injective.mem_set_image.trans (hH y)

/-- Every intrinsic label is retained separately, including distinct
source copies whose ambient cuff images happen to agree. -/
theorem correctedKernelHomeomorph_cuff_iff (P : OriginalFNIntrinsicPants M C cq)
    (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension)
    (hK : F '' P.kernel = E.kernel)
    (hH : ∀ i y, (H y).val ∈ range (P.cuff i).curve ↔ y.val ∈ range (P.cuff i).curve)
    (hlabel : ∀ i, F '' range (P.cuff i).curve = range (E.cuff i).curve)
    (i : Fin 3) (y : closure P.kernel) :
    (correctedKernelHomeomorph P E H F hK y).val ∈ range (E.cuff i).curve ↔
      y.val ∈ range (P.cuff i).curve := by
  rw [correctedKernelHomeomorph_val, ← hlabel i]
  exact F.injective.mem_set_image.trans (hH i y)

/-- The exact image statement for every full labelled intrinsic cuff,
in the form consumed by ALL-shortest seam endpoint uniqueness. -/
theorem correctedKernelHomeomorph_cuff_image (P : OriginalFNIntrinsicPants M C cq)
    (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension)
    (hK : F '' P.kernel = E.kernel)
    (hH : ∀ i y, (H y).val ∈ range (P.cuff i).curve ↔ y.val ∈ range (P.cuff i).curve)
    (hlabel : ∀ i, F '' range (P.cuff i).curve = range (E.cuff i).curve) (i : Fin 3) :
    (fun x : closure P.kernel => (correctedKernelHomeomorph P E H F hK x).val) ''
      {x : closure P.kernel | x.val ∈ range (P.cuff i).curve} = range (E.cuff i).curve := by
  let J := correctedKernelHomeomorph P E H F hK
  have he := correctedKernelHomeomorph_cuff_iff P E H F hK hH hlabel i
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (he x).mpr hx
  · intro y hy
    have hyfront : y ∈ frontier E.kernel := by
      rw [E.frontier_eq_iUnion_cuff]
      exact mem_iUnion.mpr ⟨i, hy⟩
    let y' : closure E.kernel := ⟨y, frontier_subset_closure hyfront⟩
    refine ⟨J.symm y', ?_, congrArg Subtype.val (J.apply_symm_apply y')⟩
    apply (he (J.symm y')).mp
    change (J (J.symm y')).val ∈ range (E.cuff i).curve
    rw [J.apply_symm_apply]
    exact hy

/-- Both full closed-kernel covering squares are consequences of the
actual ambient isometry, original topological comparison and source
correction. No target-own isometry or inverse-square premise is added. -/
theorem exists_corrected_kernel_native_isometry
    (P : OriginalFNIntrinsicPants M C cq) (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel)
    (hH : ∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel)
    (F : P.Extension ≃ₜ E.Extension) (hK : F '' P.kernel = E.kernel)
    (m : X ≃ₜ Y) (hF : ∀ y, E.projection (F y) = m (P.projection y))
    (A : Deck) (hA : ∀ z, P.model.halfPlaneCover z ∈ closure P.kernel →
      N.halfPlaneCover (A • z) = correctedPantsCoverMap P H m z) :
    let J := correctedKernelHomeomorph P E H F hK
    ∃ B : Deck,
      (∀ z (hz : P.model.halfPlaneCover z ∈ closure P.kernel),
        E.model.halfPlaneCover (B • z) = (J ⟨P.model.halfPlaneCover z, hz⟩).val) ∧
      ∀ z (hz : E.model.halfPlaneCover z ∈ closure E.kernel),
        P.model.halfPlaneCover (B⁻¹ • z) = (J.symm ⟨E.model.halfPlaneCover z, hz⟩).val := by
  let J := correctedKernelHomeomorph P E H F hK
  obtain ⟨B, hB⟩ := exists_corrected_intrinsic_closed_cover_square P E H F m hF A hA
  have hB' : ∀ z (hz : P.model.halfPlaneCover z ∈ closure P.kernel),
      E.model.halfPlaneCover (B • z) = (J ⟨P.model.halfPlaneCover z, hz⟩).val := hB
  exact ⟨B, hB', realSL_inverse_native_closed_square P E J
    (correctedKernelHomeomorph_open_iff P E H F hK hH) B hB'⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
