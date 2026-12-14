module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNativeMarkedReflection

/-!
# A smooth marking on the literal reflected target

The actual Douady--Earle descent smooths the composed marking on the same
mirror surface. Its genuine homotopy identifies the native class with the
already defined reflection; no new smoothing premise is introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

private def nativeClosedMarked (m : MarkedRiemannSurface.{0,0} R) : ClosedMarked R := by
  let := R.toRiemannAtlas.toChartedSpace
  exact
    { target := Surface.ofRiemannSurface m.surface.toRiemannSurface
      marking := m.marking.toHomeomorph
      qc := m.toSource.qc }

/-- A smooth positive marking on the literal mirror of the original target,
retaining its actual carrier and topology and the same reference surface. -/
def originalNativeReflectedMarked (m : MarkedRiemannSurface.{0,0} R)
    (F : SmoothSurfaceEquiv R.toRiemannSurface
      (originalMirrorNative m.surface.toSourceClosedRS).toRiemannSurface)
    (hF : PreservesComplexOrientation R.toRiemannAtlas
      (originalMirrorNative m.surface.toSourceClosedRS).toRiemannAtlas F.toHomeomorph) :
    MarkedRiemannSurface.{0,0} R :=
  { carrier := m.carrier
    topology := m.topology
    surface := originalMirrorNative m.surface.toSourceClosedRS
    marking := F
    orientation_preserving := hF }

/-- The original reflected native class has a smooth positive representative
on the exact mirror target. Its marking is homotopic to the original marking
precomposed with the given involution. -/
theorem exists_originalNativeReflectedMarked {g : ℕ} (hg : 1 < g)
    (hgenus : R.HasGenus g) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (m : MarkedRiemannSurface.{0,0} R) :
    ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface
        (originalMirrorNative m.surface.toSourceClosedRS).toRiemannSurface)
      (hF : PreservesComplexOrientation R.toRiemannAtlas
        (originalMirrorNative m.surface.toSourceClosedRS).toRiemannAtlas F.toHomeomorph),
      ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
        (m.markingMap.comp (ContinuousMap.ofClass J)) ∧
      TeichmullerSpace.mk (originalNativeReflectedMarked R m F hF) =
        originalNativeTeichmullerReflection R hg hgenus J hJ (TeichmullerSpace.mk m) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let a := nativeClosedMarked R m
  let b := originalReflectedClosedMarked R J hJ a
  let p := toClosedMarked R b
  have hX : LiZhongQC.HasGenus X g := R.hasSourceGenus hgenus
  have hY : LiZhongQC.HasGenus p.X.carrier g := by
    refine ⟨inferInstance, fun y => ?_⟩
    obtain ⟨e⟩ := hX.2 (p.marking.symm y)
    exact ⟨(fundamentalGroupHomeomorphMulEquiv p.marking.symm y).trans e⟩
  have hp : LiZhongQC.IsOrientationPreservingRS p.marking := by
    obtain ⟨K, _, hK⟩ := p.qc
    exact fun x => (hK x).isSensePreserving
  obtain ⟨F, hF, hhom⟩ := exists_smooth_in_homotopy_class_ofManifold hg hX hY p.marking hp
  refine ⟨F, hF, hhom.symm, ?_⟩
  let E := closedSourceEquiv R
  let Q := TeichmullerSpace.qcEquiv R hg hgenus
  let C := E.trans Q.symm
  have ha : C (mk a) = TeichmullerSpace.mk m := by
    apply Q.injective
    change Q (Q.symm (E (mk a))) = Q (TeichmullerSpace.mk m)
    rw [Q.apply_symm_apply]
    rfl
  have hb : TeichmullerSpace.mk (originalNativeReflectedMarked R m F hF) = C (mk b) := by
    apply Q.injective
    change Q (TeichmullerSpace.mk (originalNativeReflectedMarked R m F hF)) =
      Q (Q.symm (E (mk b)))
    rw [Q.apply_symm_apply]
    exact Quot.sound (MarkedRiemannSurface.source_equiv_ofSourceRepresentative
      (R := R) p F hF hhom.symm)
  rw [hb]
  change C (mk b) = C (originalTeichmullerReflection R J hJ
    (C.symm (TeichmullerSpace.mk m)))
  rw [← ha, C.symm_apply_apply]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
