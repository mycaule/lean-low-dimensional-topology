/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTargetIntrinsicComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCopyPoints
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyChamberContinuation

/-! The actual global cuff trace homeomorphism induced by one specified
intrinsic comparison. The two copies of a self-glued cuff remain separately
indexed, even when they belong to the same whole pants extension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

section Intrinsic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {C : Set X} {U : Set Y}
    {globalM : Fin 3 → OriginalClosedGeodesic M}
    {globalN : Fin 3 → OriginalClosedGeodesic N}

/-- Restrict the same whole comparison to a specified intrinsic cuff and
use the two original projection homeomorphisms on that cuff. -/
def OriginalFNIntrinsicPants.cuffTraceComparison
    (D : OriginalFNIntrinsicPants M C globalM) (E : OriginalFNIntrinsicPants N U globalN)
    (F : D.Extension ≃ₜ E.Extension)
    (hlabel : ∀ i, F '' range (D.cuff i).curve = range (E.cuff i).curve) (i : Fin 3) :
    range (globalM i).curve ≃ₜ range (globalN i).curve :=
  (D.cuffMap i).symm.trans
    (((F.image (range (D.cuff i).curve)).trans (Homeomorph.setCongr (hlabel i))).trans
      (E.cuffMap i))

theorem OriginalFNIntrinsicPants.cuffTraceComparison_apply_cuffMap
    (D : OriginalFNIntrinsicPants M C globalM) (E : OriginalFNIntrinsicPants N U globalN)
    (F : D.Extension ≃ₜ E.Extension)
    (hlabel : ∀ i, F '' range (D.cuff i).curve = range (E.cuff i).curve)
    (i : Fin 3) (x : range (D.cuff i).curve) :
    (D.cuffTraceComparison E F hlabel i (D.cuffMap i x)).val = E.projection (F x.val) := by
  change (E.cuffMap i _).val = _
  rw [E.cuffMap_val]
  change E.projection (F (((D.cuffMap i).symm (D.cuffMap i x)).val)) = _
  rw [(D.cuffMap i).symm_apply_apply]

end Intrinsic

section Realization
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- The actual global cuff trace comparison belonging to one literal
incident copy, with the original global cuff type retained. -/
def OriginalFNRealization.copyCuffTraceComparison
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (s : Fin (3 * g - 3) × Fin 2) : range (D.cuff s.1).curve ≃ₜ range (E.cuff s.1).curve := by
  let k := inc.copy s
  have hj : (inc.copy.symm (k.1, k.2)).1 = s.1 :=
    congrArg Prod.fst (inc.copy.symm_apply_apply s)
  let T := (D.pants k.1).cuffTraceComparison (E.pants k.1) (F k.1) (hlabel k.1) k.2
  exact (Homeomorph.setCongr (congrArg (fun j => range (D.cuff j).curve) hj.symm)).trans
    (T.trans (Homeomorph.setCongr (congrArg (fun j => range (E.cuff j).curve) hj)))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The induced comparison is the actual target projection of the image
of the specified original boundary-copy point over the given global point. -/
theorem OriginalFNRealization.copyCuffTraceComparison_val
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (s : Fin (3 * g - 3) × Fin 2) (x : range (D.cuff s.1).curve) :
    (D.copyCuffTraceComparison E F hlabel s x).val =
      (E.pants (inc.copy s).1).projection
        (F (inc.copy s).1 (D.copyPointOver s.1 x s.2).2.val.val) := by
  change ((E.pants (inc.copy s).1).cuffMap (inc.copy s).2 _).val = _
  rw [(E.pants (inc.copy s).1).cuffMap_val]
  rfl

set_option maxHeartbeats 800000 in
/-- At an original intrinsic cuff point, the comparison is its literal
projected image. The global point is specified only by that same projection. -/
theorem OriginalFNRealization.copyCuffTraceComparison_apply_projection
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (s : Fin (3 * g - 3) × Fin 2)
    (x : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve)
    (z : range (D.cuff s.1).curve)
    (hz : z.val = (D.pants (inc.copy s).1).projection x.val) :
    (D.copyCuffTraceComparison E F hlabel s z).val =
      (E.pants (inc.copy s).1).projection (F (inc.copy s).1 x.val) := by
  have hy : (D.copyPointOver s.1 z s.2).2.val.val ∈
      range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve :=
    D.copyPointOver_mem_cuff s.1 z s.2
  have hp : (D.pants (inc.copy s).1).projection (D.copyPointOver s.1 z s.2).2.val.val = z.val :=
    (D.copyPointOver s.1 z s.2).2.property
  have he : (D.copyPointOver s.1 z s.2).2.val.val = x.val :=
    (D.pants (inc.copy s).1).projection_injOn_cuff (inc.copy s).2 hy x.property (hp.trans hz)
  rw [D.copyCuffTraceComparison_val, he]

end Realization
end LowDimensionalTopology.Geometry.Teichmuller
