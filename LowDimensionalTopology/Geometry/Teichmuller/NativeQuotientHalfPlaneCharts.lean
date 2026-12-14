/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeHalfPlaneFiberGerms
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticOpenComposition
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.SigmaAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.HalfPlaneQuotientAtlas

/-! The actual native half-plane projections through a quotient of the
original tagged surfaces. Ambient analytic descent and native fiber
transport provide the raw hyperbolic atlas inputs on the same quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces OAI.Yamabe.Manifolds

variable {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    {R : ∀ i, RiemannSurface (X i)} (M : ∀ i, HyperbolicSurfaceModel (R i))
    {Y : Type} [TopologicalSpace Y] (p : (Σ i, X i) → Y) (V : Set (Σ i, X i))

def nativeQuotientHalfPlaneProjection (i : I) (z : ℍ) : Y :=
  p ⟨i, (M i).halfPlaneCover z⟩

def nativeQuotientHalfPlaneDomain (i : I) : Set ℍ :=
  (fun z : ℍ => (⟨i, (M i).halfPlaneCover z⟩ : Σ i, X i)) ⁻¹' V

/-- The actual ambient local quotient maps remain local homeomorphisms
after composition with each original half-plane covering projection. -/
theorem nativeQuotientHalfPlaneProjection_localHomeomorph
    (hp : IsLocalHomeomorphOn p V) (i : I) :
    IsLocalHomeomorphOn (nativeQuotientHalfPlaneProjection M p i)
      (nativeQuotientHalfPlaneDomain M V i) := by
  intro z hz
  have h₁ := (M i).halfPlaneCover_covering.isLocalHomeomorph z
  have h₂ := IsOpenEmbedding.sigmaMk.isLocalHomeomorph ((M i).halfPlaneCover z)
  exact LocalHomeomorphismAt.comp (hp _ hz) (LocalHomeomorphismAt.comp h₂ h₁)

/-- These original lifted domains are genuinely open. -/
theorem nativeQuotientHalfPlaneDomain_isOpen (hV : IsOpen V) (i : I) :
    IsOpen (nativeQuotientHalfPlaneDomain M V i) :=
  hV.preimage (continuous_sigmaMk.comp (M i).halfPlaneCover_covering.continuous)

omit [TopologicalSpace Y] in
/-- Covering of the quotient is inherited through the unchanged
surjective native covers, with every original component retained. -/
theorem nativeQuotientHalfPlaneProjection_cover (hp : p '' V = univ) (y : Y) :
    ∃ i z, z ∈ nativeQuotientHalfPlaneDomain M V i ∧
      nativeQuotientHalfPlaneProjection M p i z = y := by
  obtain ⟨x, hx, hxy⟩ : y ∈ p '' V := hp.symm ▸ mem_univ y
  obtain ⟨z, hz⟩ := (M x.1).halfPlaneCover_surjective x.2
  refine ⟨x.1, z, ?_, ?_⟩
  · change (⟨x.1, (M x.1).halfPlaneCover z⟩ : Σ i, X i) ∈ V
    rwa [hz]
  · change p ⟨x.1, (M x.1).halfPlaneCover z⟩ = y
    rwa [hz]

omit [TopologicalSpace Y] in
/-- All original native fiber transports are exactly the raw atlas
transition inputs; no global comparison matrix is assumed. -/
theorem nativeQuotientHalfPlaneProjection_fiber
    (ht : ∀ x ∈ V, ∀ y ∈ V, p x = p y → NativeHalfPlaneFiberGerm M p x y)
    (i : I) (z : ℍ) (hz : z ∈ nativeQuotientHalfPlaneDomain M V i)
    (j : I) (w : ℍ) (hw : w ∈ nativeQuotientHalfPlaneDomain M V j)
    (he : nativeQuotientHalfPlaneProjection M p i z = nativeQuotientHalfPlaneProjection M p j w) :
    ∃ A : SL(2, ℝ), A • z = w ∧
      (fun t => nativeQuotientHalfPlaneProjection M p j (A • t)) =ᶠ[𝓝 z]
        nativeQuotientHalfPlaneProjection M p i :=
  ht _ hz _ hw he z rfl w rfl

variable [∀ i, Nonempty (X i)]

/-- The same descended ambient analytic atlas makes each original
half-plane projection holomorphic on its actual lifted open domain. -/
theorem nativeQuotientHalfPlaneProjection_mdifferentiableAt
    (B : RiemannAtlas Y) (hV : IsOpen V)
    (ha : RiemannAnalyticMap
      ((RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)).liftLocalHomeomorph
        (Subtype.val : V → (Σ i, X i)) hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      B (fun x : V => p x.val))
    (i : I) (z : ℍ) (hz : z ∈ nativeQuotientHalfPlaneDomain M V i) :
    let := B.toChartedSpace
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (nativeQuotientHalfPlaneProjection M p i) z := by
  let := B.toChartedSpace
  let A := RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)
  let f : ℍ → (Σ i, X i) := fun w => ⟨i, (M i).halfPlaneCover w⟩
  have hf : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) A f :=
    (RiemannAtlas.sigma_mk_analytic (fun i => (R i).toRiemannAtlas) i).comp
      (M i).halfPlaneCover_analytic
  have hpc : ContinuousAt p (f z) :=
    (continuousOn_iff_continuous_domRestrict.mpr ha.continuous _ hz).continuousAt (hV.mem_nhds hz)
  have hc : ContinuousAt (nativeQuotientHalfPlaneProjection M p i) z :=
    hpc.comp hf.continuous.continuousAt
  have hg := analyticAt_comp_open_restriction (RiemannAtlas.ofManifold ℍ) A B f hf V hV p ha z hz
    (chartAt ℂ z) (chart_mem_atlas ℂ z) (mem_chart_source ℂ z)
    (chartAt ℂ (p (f z))) (chart_mem_atlas ℂ (p (f z))) (mem_chart_source ℂ (p (f z)))
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p ∘ f) z
  rw [mdifferentiableAt_iff]
  refine ⟨hc, ?_⟩
  simpa [writtenInExtChartAt, extChartAt, riemannChartMap, nativeQuotientHalfPlaneProjection, f] using
    hg.differentiableAt.differentiableWithinAt

end LowDimensionalTopology.Geometry.Teichmuller
