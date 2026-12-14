/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicCovering
public import Mathlib.Topology.Constructions.SumProd

/-! The disjoint union of actual complex atlases, retaining the original
charts on every component. This supplies the ambient analytic source for
finite pants quotient descent, without imposing connectedness on it. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces

universe u v w
variable {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)]

/-- The actual inclusion of one open disjoint-union component. -/
def sigmaRiemannSheet (i : ι) : OpenPartialHomeomorph (X i) (Σ i, X i) :=
  Topology.IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph (Sigma.mk i)

theorem sigmaRiemannSheet_apply (i : ι) (x : X i) :
    sigmaRiemannSheet i x = Sigma.mk i x := rfl

theorem sigmaRiemannSheet_symm_mk (i : ι) (x : X i) :
    (sigmaRiemannSheet i).symm (Sigma.mk i x) = x :=
  Topology.IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph_left_inv

theorem sigmaRiemannSheet_target (i : ι) :
    (sigmaRiemannSheet (X := X) i).target = range (Sigma.mk i) := by
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

def sigmaRiemannCharts (A : ∀ i, RiemannAtlas (X i)) :
    Set (OpenPartialHomeomorph (Σ i, X i) ℂ) :=
  {e | ∃ i, ∃ b ∈ (A i).charts, e = (sigmaRiemannSheet i).symm.trans b}

theorem sigmaRiemannCharts_cover (A : ∀ i, RiemannAtlas (X i)) (p : Σ i, X i) :
    ∃ e ∈ sigmaRiemannCharts A, p ∈ e.source := by
  obtain ⟨i, x⟩ := p
  obtain ⟨b, hb, hx⟩ := (A i).cover x
  refine ⟨(sigmaRiemannSheet i).symm.trans b, ⟨i, b, hb, rfl⟩, ?_, ?_⟩
  · exact (sigmaRiemannSheet i).map_source (mem_univ x)
  · change (sigmaRiemannSheet i).symm (Sigma.mk i x) ∈ b.source
    simpa only [sigmaRiemannSheet_symm_mk] using hx

theorem sigmaRiemannCharts_compatible (A : ∀ i, RiemannAtlas (X i))
    (e : OpenPartialHomeomorph (Σ i, X i) ℂ) (he : e ∈ sigmaRiemannCharts A)
    (f : OpenPartialHomeomorph (Σ i, X i) ℂ) (hf : f ∈ sigmaRiemannCharts A) :
    AnalyticOnNhd ℂ (e.symm.trans f) (e.symm.trans f).source := by
  obtain ⟨i, b, hb, rfl⟩ := he
  obtain ⟨j, c, hc, rfl⟩ := hf
  intro z hz
  have hm : Sigma.mk i (b.symm z) ∈ (sigmaRiemannSheet (X := X) j).target := hz.2.1
  rw [sigmaRiemannSheet_target] at hm
  obtain ⟨y, hy⟩ := hm
  have hij : j = i := congrArg Sigma.fst hy
  subst j
  have hzbc : z ∈ (b.symm.trans c).source := by
    refine ⟨hz.1.1, ?_⟩
    have hh := hz.2.2
    change (sigmaRiemannSheet i).symm (Sigma.mk i (b.symm z)) ∈ c.source at hh
    change b.symm z ∈ c.source
    simpa only [sigmaRiemannSheet_symm_mk] using hh
  have ha := (A i).compatible b hb c hc z hzbc
  apply ha.congr
  exact Filter.Eventually.of_forall (fun w => by
    change c (b.symm w) = c ((sigmaRiemannSheet i).symm
      (sigmaRiemannSheet i (b.symm w)))
    rw [sigmaRiemannSheet_apply, sigmaRiemannSheet_symm_mk])

/-- The original complex atlases on the actual topological disjoint union. -/
def RiemannAtlas.sigma (A : ∀ i, RiemannAtlas (X i)) : RiemannAtlas (Σ i, X i) where
  charts := sigmaRiemannCharts A
  cover := sigmaRiemannCharts_cover A
  compatible := sigmaRiemannCharts_compatible A

/-- Each literal component inclusion is analytic in its unchanged atlas. -/
theorem RiemannAtlas.sigma_mk_analytic (A : ∀ i, RiemannAtlas (X i)) (i : ι) :
    RiemannAnalyticMap (A i) (RiemannAtlas.sigma A) (Sigma.mk i) := by
  apply (riemannAnalyticMap_iff_locally _ _ _).mpr
  refine ⟨continuous_sigmaMk, ?_⟩
  intro x
  obtain ⟨b, hb, hx⟩ := (A i).cover x
  let e := (sigmaRiemannSheet i).symm.trans b
  have he : Sigma.mk i x ∈ e.source := by
    refine ⟨(sigmaRiemannSheet i).map_source (mem_univ x), ?_⟩
    change (sigmaRiemannSheet i).symm (Sigma.mk i x) ∈ b.source
    simpa only [sigmaRiemannSheet_symm_mk] using hx
  refine ⟨b, hb, hx, e, ⟨i, b, hb, rfl⟩, he, ?_⟩
  apply analyticAt_id.congr
  filter_upwards [b.open_target.mem_nhds (b.map_source hx)] with z hz
  change z = b ((sigmaRiemannSheet i).symm (Sigma.mk i (b.symm z)))
  rw [sigmaRiemannSheet_symm_mk, b.right_inv hz]

/-- A map out of the actual disjoint union is analytic exactly when all
its restrictions to the original component atlases are analytic. -/
theorem RiemannAtlas.sigma_analytic_iff (A : ∀ i, RiemannAtlas (X i))
    {Y : Type w} [TopologicalSpace Y] (B : RiemannAtlas Y) (F : (Σ i, X i) → Y) :
    RiemannAnalyticMap (RiemannAtlas.sigma A) B F ↔
      ∀ i, RiemannAnalyticMap (A i) B (fun x => F ⟨i, x⟩) := by
  refine ⟨fun h i => h.comp (RiemannAtlas.sigma_mk_analytic A i), fun h => ?_⟩
  apply (riemannAnalyticMap_iff_locally _ _ _).mpr
  refine ⟨continuous_sigma_iff.mpr (fun i => (h i).continuous), ?_⟩
  rintro ⟨i, x⟩
  obtain ⟨b, hb, hx⟩ := (A i).cover x
  obtain ⟨c, hc, hy⟩ := B.cover (F ⟨i, x⟩)
  let e := (sigmaRiemannSheet i).symm.trans b
  have he : Sigma.mk i x ∈ e.source := by
    refine ⟨(sigmaRiemannSheet i).map_source (mem_univ x), ?_⟩
    change (sigmaRiemannSheet i).symm (Sigma.mk i x) ∈ b.source
    simpa only [sigmaRiemannSheet_symm_mk] using hx
  refine ⟨e, ⟨i, b, hb, rfl⟩, he, c, hc, hy, ?_⟩
  have ha := (h i).2 b hb c hc (b x)
    (riemannChartMapDomain_mem b (fun y => F ⟨i, y⟩) c x hx hy)
  have hex : e (Sigma.mk i x) = b x := by
    change b ((sigmaRiemannSheet i).symm (Sigma.mk i x)) = b x
    rw [sigmaRiemannSheet_symm_mk]
  rw [hex]
  exact ha

end LowDimensionalTopology.Geometry.Surfaces
