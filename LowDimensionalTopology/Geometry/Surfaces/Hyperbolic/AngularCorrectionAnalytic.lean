/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnAnalytic

/-! The original analytic descent proof retains arbitrary angular time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval Manifold
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
variable {M : HyperbolicSurfaceModel R}

set_option backward.isDefEq.respectTransparency false in
/-- Any actual global elementary correction identifies the raw angular
target analytically with the unchanged original surface. The existence of
the global correction, rather than a restriction on time, is used here. -/
theorem originalCuff_angular_correction_analytic
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-t) z))
    (hoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s →
      C x = x) :
    RiemannAnalyticMap R.toRiemannAtlas S.toNative.toRiemannAtlas (C.trans m) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toNative.toRiemannAtlas.toChartedSpace
  let := S.toNative.toRiemannAtlas.isManifold
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hu := NormalizedCoefficientTransport.source_uniformization_toNative S hU
  have hmd := originalCuff_raw_chart_mdifferentiable q hq hp A Q s hs hA hcov hQA
    m F t hF hu.2.1
  have htop := originalCuff_raw_chart_topology q hq hp A Q s hs hA hcov hQA m t
  have hsheet (b : Fin 2) (z : ℍ) (hz : z ∈ angularChartDomain pQ s b) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (C.trans m) (pQ z) := by
    have hEq (w : ℍ) (hw : w ∈ angularChartDomain pQ s b) :
        (C.trans m) (pQ w) = angularRawChartMap pQ m (canonicalBandWidth s hs) t b w := by
      fin_cases b
      · rw [Homeomorph.trans_apply, hoff _ hw]
        rfl
      · rw [Homeomorph.trans_apply, hcollar _ hw]
        rfl
    refine mdifferentiableAt_of_open_cover_sheet R S.toNative.toRiemannSurface
      hpQ.1.isLocalHomeomorph hpQ.2.1 (C.trans m).continuous (htop.1 b).1 ?_ z hz
    dsimp only
    intro u hu
    exact (hmd b u hu).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨_, (htop.1 b).1.mem_nhds hu, fun w hw => hEq w hw⟩)
  have hglobal : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (C.trans m) := by
    intro x
    by_cases hx : x ∈ pQ '' closedCanonicalSlopeBand s
    · obtain ⟨z, hz, rfl⟩ := hx
      exact hsheet 1 z (closedCanonicalSlopeBand_subset_strip s hz)
    · obtain ⟨z, hz⟩ := hpQ.2.2.1 x
      change pQ z = x at hz
      rw [← hz]
      exact hsheet 0 z (show pQ z ∉ pQ '' closedCanonicalSlopeBand s by rwa [hz])
  have ha := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hglobal)
  rw [RiemannAtlas.ofManifold_toChartedSpace R.toRiemannAtlas,
    RiemannAtlas.ofManifold_toChartedSpace S.toNative.toRiemannAtlas] at ha
  exact ha

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
