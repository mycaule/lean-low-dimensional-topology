/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBandFullTurn
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedNativeTarget
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLocalDescent

/-! At one full period the actual angular correction identifies the original
surface analytically with the raw deformed target. Descend the two raw
formulas on their entire open sheets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval Manifold
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


/-- Descend complex differentiability on one open sheet of a holomorphic
covering, using the original complex atlases on both surfaces. -/
theorem mdifferentiableAt_of_open_cover_sheet
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface X) (S : RiemannSurface Y)
    {p : ℍ → X} (hl : IsLocalHomeomorph p)
    (hp : let := R.toRiemannAtlas.toChartedSpace
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p)
    {f : X → Y} (hf : Continuous f) {U : Set ℍ} (ho : IsOpen U)
    (hmd : let := S.toRiemannAtlas.toChartedSpace
      ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ p) z) (z : ℍ) (hz : z ∈ U) :
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (p z) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  let V : TopologicalSpace.Opens ℍ := ⟨U, ho⟩
  let q : V → X := fun v => p v.val
  have hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : V → ℍ) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable (by simp)
  have hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := hp.comp hv
  have hcomp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ q) := fun v =>
    (hmd v.val v.property).comp v (hv v)
  have hqa := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hq)
  have hca := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hcomp)
  rw [RiemannAtlas.ofManifold_toChartedSpace R.toRiemannAtlas] at hqa
  rw [RiemannAtlas.ofManifold_toChartedSpace S.toRiemannAtlas] at hca
  exact hqa.mdifferentiableAt_of_comp_localHomeomorph
    (hl.comp V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph) hf hca ⟨z, hz⟩

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
variable {M : HyperbolicSurfaceModel R}

/-- At time equal to one full cuff length, undoing the actual annular
twist makes the QC marking an analytic equivalence on the whole surface. -/
theorem originalCuff_full_turn_analytic
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s (2 * s)) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z))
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
    m F (2 * s) hF hu.2.1
  have htop := originalCuff_raw_chart_topology q hq hp A Q s hs hA hcov hQA m (2 * s)
  have hsheet (b : Fin 2) (z : ℍ) (hz : z ∈ angularChartDomain pQ s b) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (C.trans m) (pQ z) := by
    have hEq (w : ℍ) (hw : w ∈ angularChartDomain pQ s b) :
        (C.trans m) (pQ w) = angularRawChartMap pQ m (canonicalBandWidth s hs) (2 * s) b w := by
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
