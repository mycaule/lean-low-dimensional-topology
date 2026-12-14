/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyCurveChamber
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffMap
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedKernelMap

/-! A genuine whole-disc lift of the original marked transport carries
each literal source-copy chamber onto the same literal target-copy chamber.
The original seam is mapped through the actual closed-kernel map, whose
given cuff and kernel images retain the label. Only actual cover-path
uniqueness is used; no smoothness or side preservation is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

set_option maxHeartbeats 1600000 in
/-- An actual lift of the same given marked transport sends the source
whole chamber of each literal copy at its selected foot onto the target
whole chamber of that same copy at the actual mapped foot. -/
theorem discLift_image_copyChamber
    (t : OriginalFNMarkedTransport D₀ m D)
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hF : ∀ z, N.discCover (F z) = t.map (M.discCover z))
    (j : Fin (3 * g - 3)) (c : Fin 2)
    (u : extendedUnitDisc) (hu : M.discCover u = (D₀.foot (j, c)).val) :
    F '' (D₀.copyChamber j (D₀.foot (j, c)) u hu c).val =
      (D.copyChamber j (t.cuffHomeomorph j (D₀.foot (j, c))) (F u)
        ((hF u).trans (congrArg t.map hu)) c).val := by
  let a := (inc.copy (j, c)).1
  let i := (inc.copy (j, c)).2
  let P₀ := D₀.pants a
  let P := D.pants a
  let α : C(I, X) := P₀.projection.comp (D₀.seam (j, c)).curve
  let v := M.discCover_covering.liftPath α u hu.symm
  have hv (s : I) : M.discCover (v s) = P₀.projection ((D₀.seam (j, c)).curve s) :=
    congrFun (M.discCover_covering.liftPath_lifts α u hu.symm) s
  have hv0 : v 0 = u := M.discCover_covering.liftPath_zero α u hu.symm
  let b : C(I, closure P₀.kernel) := ⟨fun s =>
    ⟨(D₀.seam (j, c)).curve s, D₀.seam_closed (j, c) (mem_range_self s)⟩,
    (D₀.seam (j, c)).curve.continuous.subtype_mk _⟩
  let p : C(I, P.Extension) := ⟨fun s => (t.closureMap a (b s)).val,
    continuous_subtype_val.comp ((t.closureMap a).continuous.comp b.continuous)⟩
  have hp0 : p 0 ∈ range (P.cuff i).curve := by
    have hm : t.closureMap a (b 0) ∈ (t.closureMap a) ''
        {z : closure P₀.kernel | z.val ∈ range (P₀.cuff i).curve} :=
      mem_image_of_mem (t.closureMap a) (D₀.seam_start (j, c))
    rw [t.closure_cuff] at hm
    exact hm
  have hpint (s : I) (hs : s ∈ Ioo (0 : I) 1) : p s ∈ P.kernel := by
    have hm : t.closureMap a (b s) ∈ (t.closureMap a) ''
        {z : closure P₀.kernel | z.val ∈ P₀.kernel} :=
      mem_image_of_mem (t.closureMap a) (D₀.seam_interior (j, c) s hs)
    rw [t.closureMap_image_kernel] at hm
    exact hm
  have hproj (s : I) : P.projection (p s) = t.map (P₀.projection ((D₀.seam (j, c)).curve s)) :=
    t.closure_projection a (b s)
  let w : C(I, extendedUnitDisc) := ⟨fun s => F (v s), F.continuous.comp v.continuous⟩
  have hw (s : I) : N.discCover (w s) = P.projection (p s) := by
    change N.discCover (F (v s)) = _
    rw [hF, hv, hproj]
  have hw0 : w 0 = F u := congrArg F hv0
  let x := t.cuffHomeomorph j (D₀.foot (j, c))
  have hpx : P.projection (p 0) = x.val := hproj 0
  let L₀ := range (fun k => range (D₀.cuff k).curve)
  let L := range (fun k => range (D.cuff k).curve)
  have hcut : t.map '' ⋃₀ L₀ = ⋃₀ L := by
    change t.map '' (⋃ k, range (D₀.cuff k).curve) = ⋃ k, range (D.cuff k).curve
    rw [image_iUnion]
    exact iUnion_congr t.map_image_cuff
  have hFK : F '' (M.discCover ⁻¹' ⋃₀ L₀) = N.discCover ⁻¹' ⋃₀ L := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change N.discCover (F y) ∈ ⋃₀ L
      rw [hF]
      exact hcut.le (mem_image_of_mem t.map hy)
    · intro hz
      refine ⟨F.symm z, ?_, F.apply_symm_apply z⟩
      have hm : t.map (M.discCover (F.symm z)) ∈ t.map '' ⋃₀ L₀ := by
        rw [← hF, F.apply_symm_apply]
        exact hcut.symm.le hz
      exact t.map.injective.mem_set_image.mp hm
  have hC := cutAdjacentComponents_image_mem F (M.discCover ⁻¹' ⋃₀ L₀) u
    (D₀.copyChamber j (D₀.foot (j, c)) u hu c).property
  rw [hFK] at hC
  have hB := (D.copyChamber j x (F u) ((hF u).trans (congrArg t.map hu)) c).property
  let s : I := ⟨1 / 2, by norm_num⟩
  have hs : s ∈ Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have hvC : v s ∈ (D₀.copyChamber j (D₀.foot (j, c)) u hu c).val := by
    have hm := D₀.seam_disc_lift_mem_copyChamber j c v hv s hs
    exact (D₀.copyChamber_congr_lift j (D₀.foot (j, c)) (v 0) u (hv 0) hu c hv0).le hm
  have hwC : w s ∈ F '' (D₀.copyChamber j (D₀.foot (j, c)) u hu c).val :=
    mem_image_of_mem F hvC
  have hwB : w s ∈ (D.copyChamber j x (F u) ((hF u).trans (congrArg t.map hu)) c).val := by
    have hm := D.intrinsic_curve_disc_lift_mem_copyChamber j c p hp0 hpint x hpx w hw s hs
    exact (D.copyChamber_congr_lift j x (w 0) (F u) ((hw 0).trans hpx)
      ((hF u).trans (congrArg t.map hu)) c hw0).le hm
  obtain ⟨y, _hy, hyC, _huC⟩ := hC
  obtain ⟨z, _hz, hzB, _huB⟩ := hB
  have hyw := hyC.symm.le hwC
  have hzw := hzB.symm.le hwB
  exact hyC.symm.trans ((connectedComponentIn_eq hyw).trans
    ((connectedComponentIn_eq hzw).symm.trans hzB))

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
