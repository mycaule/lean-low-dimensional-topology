/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticRealizationTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorMarkedTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport

/-! The actual analytic image realization retains its precise original
BV phase and admits the full marked transport when the ambient analytic
target change witnesses equivalence of the original markings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- The complete BV phase of each original cuff is unchanged by the
actual analytic image construction. The same ordered actual feet and
every prefix length are transported through the genuine covering square. -/
theorem OriginalFNAnalyticConstruction.phase_eq
    {D : OriginalFNRealization M inc} {e : X ≃ₜ Y}
    (C : OriginalFNAnalyticConstruction D N e) (j : Fin (3 * g - 3)) :
    C.realization.phase j = D.phase j := by
  let E := C.realization
  have hfoot (s : Fin (3 * g - 3) × Fin 2) :
      originalCuffMappedFoot (D.cuff s.1) (E.cuff s.1) e (C.cuff_curve s.1) (D.foot s) =
        E.foot s := by
    apply Subtype.ext
    change e ((D.pants (inc.copy s).1).projection ((D.seam s).curve 0)) =
      (E.pants (inc.copy s).1).projection ((E.seam s).curve 0)
    exact (C.intrinsic_projection (inc.copy s).1 _).symm.trans
      (congrArg (E.pants (inc.copy s).1).projection (C.seam_curve s 0).symm)
  have hphase := (originalCuffTwistPhase_of_covering_isometry (D.cuff j) (E.cuff j)
    (D.simple j) (E.simple j) e (hSLIsometry C.matrix) C.cover (C.cuff_curve j)).2
      (D.foot (j, 0)) (D.foot (j, 1))
  rw [hfoot (j, 0), hfoot (j, 1)] at hphase
  exact hphase

/-- A genuine analytic change between equivalent marked targets
transports the complete original marked correspondence. The original
closed-kernel maps and every intrinsic boundary-copy label are composed
with the actual analytic image map, including self-glued cuff copies. -/
def OriginalFNAnalyticConstruction.markedTransport
    {Z : Type} [TopologicalSpace Z] {T : ClosedRiemannSurface Z}
    {B : HyperbolicSurfaceModel T.toRiemannSurface}
    {D₀ : OriginalFNRealization B inc}
    {m n : MarkedRiemannSurface.{0,0} T}
    {M : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    {N : HyperbolicSurfaceModel n.surface.toRiemannSurface}
    {D : OriginalFNRealization M inc}
    (t : OriginalFNMarkedTransport D₀ m D) {e : m.carrier ≃ₜ n.carrier}
    (C : OriginalFNAnalyticConstruction D N e)
    (hmark : ContinuousMap.Homotopic ((ContinuousMap.ofClass e).comp m.markingMap) n.markingMap) :
    OriginalFNMarkedTransport D₀ n C.realization := by
  let E := C.realization
  let K (a : Fin (2 * g - 2)) : closure (D.pants a).kernel ≃ₜ closure (E.pants a).kernel :=
    ((C.intrinsic a).image _).trans (Homeomorph.setCongr (C.intrinsic_closure a))
  refine
    { map := t.map.trans e
      marking_homotopy := ?_
      cuff_orientation := ?_
      component_image := ?_
      closureMap := fun a => (t.closureMap a).trans (K a)
      closure_projection := ?_
      closure_cuff := ?_ }
  · exact ((ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e)).comp t.marking_homotopy).trans
      hmark
  · intro j
    have hmarkloop := LiZhongQC.s30b_fh_of_homotopic hmark (D₀.cuff j).toLoop
    have hmap := LiZhongQC.s30b_fh_map e.continuous (t.cuff_orientation j)
    have hcurve : LiZhongQC.FreelyHomotopic
        ⟨e (D.cuff j).toLoop.1, (D.cuff j).toLoop.2.map e.continuous⟩ (E.cuff j).toLoop := by
      apply LiZhongQC.s30b_fh_of_eq
      intro u
      exact (C.cuff_curve j u).symm
    exact LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hmarkloop)
      (LiZhongQC.s30b_fh_trans hmap hcurve)
  · intro a
    change (fun x => e (t.map x)) '' (D₀.component a).val = (E.component a).val
    rw [← image_image e t.map (D₀.component a).val, t.component_image, C.component_image]
  · intro a x
    change (E.pants a).projection (C.intrinsic a ((t.closureMap a) x).val) =
      e (t.map ((D₀.pants a).projection x.val))
    rw [C.intrinsic_projection, t.closure_projection]
  · intro a i
    have hci : C.intrinsic a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve := by
      rw [show (((E.pants a).cuff i).curve : ℝ → (E.pants a).Extension) =
        (C.intrinsic a) ∘ ((D.pants a).cuff i).curve from funext (C.intrinsic_cuff a i), range_comp]
    have hK : K a '' {x : closure (D.pants a).kernel | x.val ∈ range ((D.pants a).cuff i).curve} =
        {x : closure (E.pants a).kernel | x.val ∈ range ((E.pants a).cuff i).curve} :=
      homeomorph_restricted_set_image (C.intrinsic a) _ _ (C.intrinsic_closure a) _ _ hci
    change (fun x => K a (t.closureMap a x)) ''
      {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff i).curve} = _
    rw [← image_image (K a) (t.closureMap a)
      {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff i).curve},
      t.closure_cuff, hK]

end LowDimensionalTopology.Geometry.Teichmuller
