/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawInverseAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticNativeHalfPlaneInverseCharts
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHyperbolicAtlasCoverGerms

/-! The actual two-chart angular atlas agrees with every given native
hyperbolic model of the same raw marked target. All chart coverage,
analyticity, normalized overlaps, metric equality, and local isometry
germs are supplied from the unchanged original raw angular data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian LocalPoincareAtlas
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
variable {M : HyperbolicSurfaceModel R}

/-- The actual raw angular inverse charts are analytic in the unchanged
native target atlas, with the raw uniformization's original charted space. -/
theorem originalCuff_raw_native_atlas_analytic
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
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F)) :
    let T := angularRawInverseChart (LiZhongQC.adjustProjection M.halfPlaneCover Q)
      m (canonicalBandWidth s hs) s t
    ∀ i (e : OriginalComplexChart S.toNative.toRiemannSurface),
      AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source := by
  have hmd := originalCuff_raw_chart_mdifferentiable q hq hp A Q s hs hA hcov hQA m F t hF hU.2.1
  dsimp only
  intro i e
  exact analytic_native_halfPlane_sheet_inverse
    (angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
      (canonicalBandWidth s hs) t i.1)
    (angularChartDomain (LiZhongQC.adjustProjection M.halfPlaneCover Q) s i.1)
    (hmd i.1) i.2.val i.2.property.1 i.2.property.2 e.val e.property

/-- The same raw angular atlas has actual positive real-SL native-cover
germs. No hyperbolic atlas, metric, or local-isometry conclusion is assumed. -/
theorem originalCuff_raw_native_cover_realSL_germ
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
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    let T := angularRawInverseChart (LiZhongQC.adjustProjection M.halfPlaneCover Q)
      m (canonicalBandWidth s hs) s t
    ∀ i z, N.halfPlaneCover z ∈ (T i).source →
      ∃ B : Deck, (fun w => T i (N.halfPlaneCover w)) =ᶠ[𝓝 z] fun w => B • w := by
  let T := angularRawInverseChart (LiZhongQC.adjustProjection M.halfPlaneCover Q)
    m (canonicalBandWidth s hs) s t
  have hcover := originalCuff_raw_inverse_atlas_covers q hq hp A Q s hs hA hcov hQA m t
  have ha := originalCuff_raw_native_atlas_analytic q hq hp A Q s hs hA hcov hQA S m F t hF hU
  have hoverlap := originalCuff_raw_inverse_atlas_overlap q hq hp A Q s hs hA hcov hQA m t
  exact native_halfPlane_cover_realSL_germ S.toNative T hcover ha hoverlap N

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
