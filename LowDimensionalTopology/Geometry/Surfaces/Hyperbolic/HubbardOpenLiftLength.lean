module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringProjectionLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexLengthMetric

/-! For an actual convex chosen lift, the distance in the exact-stabilizer
kernel is the length infimum measured in the unchanged original open region.
All original-atlas BV curves are transported using the true cover square. -/

public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)

/-- The original projection sends the actual open kernel back into the
same original open region. -/
theorem openLiftKernel_projection_mem (hP : IsOpen P) (hconn : IsPathConnected P)
    (y : pantsNielsenKernel M P s) : pantsNielsenExtensionProjection M P s y.val ∈ P := by
  obtain ⟨p, hp⟩ := (openLiftKernelHomeomorph M P s hP hconn).surjective y
  rw [← hp, openLiftKernelHomeomorph_original_projection]
  exact p.property

/-- Convexity of the real full preimage gives the original-piece BV distance;
no intrinsic metric or length-equivalence certificate is assumed. -/
theorem openLiftKernel_hubbard_lengthInf_eq_distance
    (hP : IsOpen P) (hconn : IsPathConnected P)
    (hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M P s)) (a b : P) :
    hubbardPieceLengthInf M P a b = ENNReal.ofReal
      ((pantsNielsenExtensionModel M P s).distance
        (openLiftKernelHomeomorph M P s hP hconn a).val
        (openLiftKernelHomeomorph M P s hP hconn b).val) := by
  let N := pantsNielsenExtensionModel M P s
  let E := openLiftKernelHomeomorph M P s hP hconn
  let f := pantsNielsenExtensionProjection M P s
  have hcover (z : ℍ) : f (N.halfPlaneCover z) = M.halfPlaneCover z := rfl
  apply le_antisymm
  · obtain ⟨q, h₀, h₁, hlen, hmem⟩ :=
      N.exists_c1_length_eq_distance_mem_of_hConvex_preimage
        (pantsNielsenKernel M P s) hconv (E a) (E b)
    have hMq : R.toRiemannAtlas.IsRectifiableCurve (f.comp q.toRectifiable.curve) :=
      (rectifiable_iff_of_halfPlaneCover_square M N f hcover q.toRectifiable.curve).mp
        q.toRectifiable.rectifiable
    let r : RiemannSurfaceRectifiableCurvePiece R := ⟨f.comp q.toRectifiable.curve, hMq⟩
    have hr₀ : r.curve 0 = a.val := by
      change f (q.curve 0) = a.val
      rw [h₀]
      exact openLiftKernelHomeomorph_original_projection M P s hP hconn a
    have hr₁ : r.curve 1 = b.val := by
      change f (q.curve 1) = b.val
      rw [h₁]
      exact openLiftKernelHomeomorph_original_projection M P s hP hconn b
    have hrmem (t : I) : r.curve t ∈ P :=
      openLiftKernel_projection_mem M P s hP hconn ⟨q.curve t, hmem t⟩
    calc
      hubbardPieceLengthInf M P a b ≤ M.rectifiableCurveLength r :=
        iInf_le_of_le r (iInf_le_of_le hr₀ (iInf_le_of_le hr₁ (iInf_le _ hrmem)))
      _ = N.rectifiableCurveLength q.toRectifiable :=
        (rectifiableCurveLength_eq_of_halfPlaneCover_square M N f hcover
          q.toRectifiable.curve q.toRectifiable.rectifiable hMq).symm
      _ = ENNReal.ofReal q.length := q.toRectifiable_length
      _ = _ := congrArg ENNReal.ofReal hlen
  · apply le_iInf
    intro q
    apply le_iInf
    intro h₀
    apply le_iInf
    intro h₁
    apply le_iInf
    intro hmem
    let c : C(I, P) := ⟨fun t => ⟨q.curve t, hmem t⟩, q.curve.continuous.subtype_mk _⟩
    let α : C(I, PantsNielsenExtension M P s) :=
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(pantsNielsenKernel M P s, PantsNielsenExtension M P s)).comp
          ((ContinuousMap.ofClass E).comp c)
    have hproj : f.comp α = q.curve := by
      ext t
      exact openLiftKernelHomeomorph_original_projection M P s hP hconn (c t)
    have hα : (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.IsRectifiableCurve α :=
      (rectifiable_iff_of_halfPlaneCover_square M N f hcover α).mpr (hproj.symm ▸ q.rectifiable)
    let r : RiemannSurfaceRectifiableCurvePiece (pantsNielsenExtensionRiemannSurface M P s) := ⟨α, hα⟩
    have hr₀ : r.curve 0 = (E a).val := by
      apply congrArg (fun p : P => (E p).val)
      exact Subtype.ext h₀
    have hr₁ : r.curve 1 = (E b).val := by
      apply congrArg (fun p : P => (E p).val)
      exact Subtype.ext h₁
    have hm : R.toRiemannAtlas.IsRectifiableCurve (f.comp α) := hproj.symm ▸ q.rectifiable
    have hlength : N.rectifiableCurveLength r = M.rectifiableCurveLength q :=
      (rectifiableCurveLength_eq_of_halfPlaneCover_square M N f hcover α hα hm).trans
        (M.rectifiableCurveLength_congr ⟨f.comp α, hm⟩ q (fun t => congrArg (fun c : C(I, X) => c t) hproj))
    calc
      ENNReal.ofReal (N.distance (E a).val (E b).val) ≤ N.rectifiableCurveLength r := by
        simpa only [hr₀, hr₁] using N.ofReal_distance_le_rectifiableCurveLength r
      _ = M.rectifiableCurveLength q := hlength

end LowDimensionalTopology.Geometry.Surfaces
