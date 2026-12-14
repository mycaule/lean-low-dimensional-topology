/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConvexLift
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHyperbolicLiftRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectedSourceGerms

/-! The genuine corrected source pants has one positive hyperbolic
isometry on its complete lifted closed kernel. Both its continuous lift
and every native target chart germ are constructed from the original
data. Actual source chart squares are the sole intermediate interface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Given the actual corrected source chart squares, produce one real-SL
covering square on the whole closed pants, including every full cuff lift.
No continuous lift, target isometry or metric equality is an input. -/
theorem corrected_pants_exists_realSL_closed_cover_square
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {cuff : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C cuff)
    (H : closure P.kernel ≃ₜ closure P.kernel)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface)
    (hsource :
      let T := angularRawInverseChart
        (LiZhongQC.adjustProjection M.halfPlaneCover Q) m (canonicalBandWidth s hs) s t
      ∀ x, P.model.halfPlaneCover x ∈ P.kernel →
        ∃ i, correctedPantsCoverMap P H m x ∈ (T i).source ∧
          ∃ B : Deck, (fun z => T i (correctedPantsCoverMap P H m z)) =ᶠ[𝓝 x]
            fun z => B • z) :
    ∃ B : Deck, ∀ z, P.model.halfPlaneCover z ∈ closure P.kernel →
      N.halfPlaneCover (B • z) = correctedPantsCoverMap P H m z := by
  let := S.toNative.t2Space
  let U := P.model.halfPlaneCover ⁻¹' P.kernel
  let f := correctedPantsCoverMap P H m
  let T := angularRawInverseChart (LiZhongQC.adjustProjection M.halfPlaneCover Q)
    m (canonicalBandWidth s hs) s t
  obtain ⟨ho, hc, hn⟩ := OriginalFNIntrinsicPants.native_kernel_lift_geometry P
  obtain ⟨G, hG, hproj⟩ := OriginalFNIntrinsicPants.exists_corrected_native_cover_lift P H m N
  have hnatives := originalCuff_raw_native_cover_realSL_germ q hq hp A Q s hs hA hcov hQA
    S m F t hF hU N
  obtain ⟨B, hB⟩ := exists_realSL_eqOn_of_cover_chart_germs N.halfPlaneCover T f
    ho hc.isPreconnected hn G hG hproj hnatives (fun x hx => hsource x hx)
  have heq : EqOn (fun z : ℍ => N.halfPlaneCover (B • z)) f U := by
    intro z hz
    exact (congrArg N.halfPlaneCover (hB hz)).trans (hproj z hz)
  have hcl : closure U = P.model.halfPlaneCover ⁻¹' closure P.kernel :=
    (P.model.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      P.model.halfPlaneCover_covering.continuous P.kernel).symm
  have hf : ContinuousOn f (closure U) := by
    rw [hcl]
    exact correctedPantsCoverMap_continuousOn_closed P H m
  have hbcont : Continuous (fun z : ℍ => N.halfPlaneCover (B • z)) :=
    N.halfPlaneCover_covering.continuous.comp (hSLIsometry B).continuous
  have heqcl := heq.of_subset_closure hbcont.continuousOn hf subset_closure Subset.rfl
  refine ⟨B, fun z hz => heqcl ?_⟩
  rwa [hcl]

/-- Every actual source pants in the original angular deformation admits
one native isometry on its entire lifted closed kernel, with the genuine
completed source correction and its exact original projection. All local
charts, lifts, source squares and target metric comparisons are produced. -/
theorem OriginalFNRealization.exists_actual_piece_native_isometry
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface)
    (a : Fin (2 * g - 2)) :
    let P := D.pants a
    ∃ H : closure P.kernel ≃ₜ closure P.kernel,
      (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
      ∃ B : Deck, ∀ z, P.model.halfPlaneCover z ∈ closure P.kernel →
        N.halfPlaneCover (B • z) = correctedPantsCoverMap P H m z := by
  obtain ⟨H, hopen, hsource⟩ :=
    OriginalFNRealization.exists_actual_piece_source_chart_germs
      D j hp A Q s hs hA hcov hQA a t m
  refine ⟨H, hopen, ?_⟩
  exact corrected_pants_exists_realSL_closed_cover_square (D.pants a) H
    (D.cuff j) (D.simple j) hp A Q s hs hA hcov hQA S m F t hF hU N hsource

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
