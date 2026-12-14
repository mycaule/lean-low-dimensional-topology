/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSameRawMapRealization
public import LowDimensionalTopology.Geometry.Teichmuller.QCMarkingSameTargetRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffNativeLengths

/-! The actual raw angular QC target produces its native marked
representative and COMPLETE original FN realization, on the unchanged
carrier and atlas. The original raw marking remains the actual transport
map. All global traces, full BV lengths, intrinsic cuffs, component labels,
and all-competitor shortest seams are constructed; no target geometry or
marked-class certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The actual raw target and canonical solution suffice for the whole
native marked realization in ANY given hyperbolic model of that same
actual target. All produced objects retain the original raw marking map,
source incidence labels and actual full cuff clocks. -/
theorem OriginalFNRealization.exists_raw_angular_native_realization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ (μ : LiZhongQC.MarkedRS X) (F : ℍ ≃ₜ ℍ) (t : ℝ)
      (_hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
        (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
      (_hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
        (Γ.map (MulAut.conj Q).toMonoidHom) F)
        (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) μ.marking F))
      (N : HyperbolicSurfaceModel μ.X.toNative.toRiemannSurface),
      ∃ (Fs : SmoothSurfaceEquiv R.toRiemannSurface μ.X.toNative.toRiemannSurface)
        (hFs : PreservesComplexOrientation R.toRiemannAtlas μ.X.toNative.toRiemannAtlas Fs.toHomeomorph),
        let n := MarkedRiemannSurface.ofSourceRepresentative (R := R) μ Fs hFs
        ContinuousMap.Homotopic (ContinuousMap.ofClass μ.marking) n.markingMap ∧
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) n.toSource =
          Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ ∧
        ∃ (E : OriginalFNRealization N inc) (u : OriginalFNMarkedTransport D n E)
          (F0 : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension),
          u.map = μ.marking ∧
          (∀ a, (E.component a).val = μ.marking '' (D.component a).val) ∧
          (∀ a, F0 a '' (D.pants a).kernel = (E.pants a).kernel) ∧
          (∀ a, F0 a '' closure (D.pants a).kernel = closure (E.pants a).kernel) ∧
          (∀ a x, (E.pants a).projection (F0 a x) = μ.marking ((D.pants a).projection x)) ∧
          (∀ a i, F0 a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve) ∧
          (∀ a x, (u.closureMap a x).val = F0 a x.val) ∧
          (∀ k, μ.marking '' range (D.cuff k).curve = range (E.cuff k).curve) ∧
          (∀ k, (E.cuff k).length = (D.cuff k).length) ∧
          ∀ k, LiZhongQC.FreelyHomotopic
            ⟨μ.marking (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map μ.marking.continuous⟩
            (E.cuff k).toLoop := by
  let := R.toRiemannAtlas.toChartedSpace
  dsimp only
  intro μ F t hF hU N
  obtain ⟨Fs, hFs, hhom, hclass⟩ := exists_same_target_native_marking R hg hgenus μ
  let n := MarkedRiemannSurface.ofSourceRepresentative (R := R) μ Fs hFs
  have hmark : ContinuousMap.Homotopic (ContinuousMap.ofClass μ.marking) n.markingMap := hhom
  obtain ⟨q, _f, hsimple, _hdistinct, _hdecomposing, _hfmark, _himage, hfree⟩ :=
    D.exists_marked_cuff_straightening hg hgenus n N
  have hrawfree (k : Fin (3 * g - 3)) : LiZhongQC.FreelyHomotopic
      ⟨μ.marking (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map μ.marking.continuous⟩ (q k).toLoop :=
    LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_homotopic hmark (D.cuff k).toLoop) (hfree k)
  have htrace := OriginalFNRealization.all_cuff_marked_traces_of_raw_angular
    D j hp A Q s hs hA hcov hQA μ.X μ.marking F t hF hU N q hrawfree
  have hlength := OriginalFNRealization.all_cuff_lengths_eq_of_raw_angular
    D j hp A Q s hs hA hcov hQA μ.X μ.marking F t hF hU N q hsimple hrawfree
  obtain ⟨E, u, F0, hq, hmap, hcomponent, hK, hcl, hproj, hlabel, hclosed⟩ :=
    OriginalFNRealization.exists_same_raw_map_marked_realization D n N μ.marking q hsimple htrace hmark hrawfree
  refine ⟨Fs, hFs, hmark, hclass, E, u, F0, hmap, hcomponent, hK, hcl, hproj, hlabel, hclosed, ?_, ?_, ?_⟩
  · simpa only [hq] using htrace
  · simpa only [hq] using hlength
  · simpa only [hq] using hrawfree

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
