/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticChartWindingTransport
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.PlaneEmbeddingWindingSign

/-! # Uniform winding sign of a connected plane domain embedded in an analytic surface -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis

private def analyticEmbeddingSignAt
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (H : ℂ → X) (p : ℂ) (d : ℤ) : Prop :=
  ∀ c ∈ A.charts, H p ∈ c.source → HasLocalWindingAt (c ∘ H) p d

private theorem embedding_chart_continuous_injective
    {X : Type} [TopologicalSpace X] (H : ℂ → X) {U : Set ℂ}
    (hc : ContinuousOn H U) (hi : InjOn H U) (c : OpenPartialHomeomorph X ℂ) :
    ContinuousOn (c ∘ H) (U ∩ H ⁻¹' c.source) ∧ InjOn (c ∘ H) (U ∩ H ⁻¹' c.source) := by
  constructor
  · exact c.continuousOn.comp (hc.mono inter_subset_left) (fun _ hz => hz.2)
  · intro z hz w hw heq
    exact hi hz.1 hw.1 (c.injOn hz.2 hw.2 heq)

private theorem analyticEmbeddingSignAt_of_chart
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (H : ℂ → X) {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn H U) (hi : InjOn H U)
    {p : ℂ} (hp : p ∈ U) {d : ℤ} (hd : d = 1 ∨ d = -1)
    (c : OpenPartialHomeomorph X ℂ) (hcA : c ∈ A.charts) (hpc : H p ∈ c.source)
    (hw : HasLocalWindingAt (c ∘ H) p d) : analyticEmbeddingSignAt A H p d := by
  intro c' hc'A hpc'
  exact localWindingSign_change_analytic_chart A H hU hc c c' hcA hc'A
    (embedding_chart_continuous_injective H hc hi c).2 hp hpc hpc' hd hw

private theorem exists_analyticEmbeddingSignAt
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (H : ℂ → X) {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn H U) (hi : InjOn H U)
    {p : ℂ} (hp : p ∈ U) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ analyticEmbeddingSignAt A H p d := by
  obtain ⟨c, hcA, hpc⟩ := A.cover (H p)
  have hD : IsOpen (U ∩ H ⁻¹' c.source) := hc.isOpen_inter_preimage hU c.open_source
  obtain ⟨hcc, hci⟩ := embedding_chart_continuous_injective H hc hi c
  obtain ⟨d, hd, hw⟩ := exists_localWindingSign_of_embedding hD hcc hci ⟨hp, hpc⟩
  exact ⟨d, hd, analyticEmbeddingSignAt_of_chart A H hU hc hi hp hd c hcA hpc hw⟩

private theorem analyticEmbeddingSignAt_eventually
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (H : ℂ → X) {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn H U) (hi : InjOn H U)
    {p : ℂ} (hp : p ∈ U) {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hw : analyticEmbeddingSignAt A H p d) :
    ∀ᶠ q in 𝓝 p, analyticEmbeddingSignAt A H q d := by
  obtain ⟨c, hcA, hpc⟩ := A.cover (H p)
  have hD : IsOpen (U ∩ H ⁻¹' c.source) := hc.isOpen_inter_preimage hU c.open_source
  obtain ⟨hcc, hci⟩ := embedding_chart_continuous_injective H hc hi c
  filter_upwards [(hw c hcA hpc).eventually hD ⟨hp, hpc⟩ hcc hci,
    hD.mem_nhds ⟨hp, hpc⟩] with q hq hqD
  exact analyticEmbeddingSignAt_of_chart A H hU hc hi hqD.1 hd c hcA hqD.2 hq

private theorem analyticEmbeddingSignAt_unique
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (H : ℂ → X) {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn H U) (hi : InjOn H U)
    {p : ℂ} (hp : p ∈ U) {d f : ℤ}
    (hd : analyticEmbeddingSignAt A H p d) (hf : analyticEmbeddingSignAt A H p f) : d = f := by
  obtain ⟨c, hcA, hpc⟩ := A.cover (H p)
  have hD : IsOpen (U ∩ H ⁻¹' c.source) := hc.isOpen_inter_preimage hU c.open_source
  obtain ⟨hcc, hci⟩ := embedding_chart_continuous_injective H hc hi c
  exact (hd c hcA hpc).unique (hf c hcA hpc) hD ⟨hp, hpc⟩ hcc hci

/-- A continuous embedding of any connected open plane domain into an
analytic surface has one common winding sign in every actual target chart. -/
theorem exists_uniform_analyticEmbedding_windingSign
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (H : ℂ → X) {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hc : ContinuousOn H U) (hi : InjOn H U) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∀ c ∈ A.charts, ∀ p ∈ U ∩ H ⁻¹' c.source, HasLocalWindingAt (c ∘ H) p d := by
  let P := {p : ℂ | p ∈ U ∧ analyticEmbeddingSignAt A H p 1}
  let N := {p : ℂ | p ∈ U ∧ analyticEmbeddingSignAt A H p (-1)}
  have hopen (d : ℤ) (hd : d = 1 ∨ d = -1) :
      IsOpen {p : ℂ | p ∈ U ∧ analyticEmbeddingSignAt A H p d} := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    filter_upwards [hU.mem_nhds hp.1,
      analyticEmbeddingSignAt_eventually A H hU hc hi hp.1 hd hp.2] with q hq hq'
    exact ⟨hq, hq'⟩
  have hP : IsOpen P := hopen 1 (Or.inl rfl)
  have hN : IsOpen N := hopen (-1) (Or.inr rfl)
  have hdisj : Disjoint P N := by
    rw [disjoint_left]
    intro p hp hn
    have heq := analyticEmbeddingSignAt_unique A H hU hc hi hp.1 hp.2 hn.2
    norm_num at heq
  have hcover : U ⊆ P ∪ N := by
    intro p hp
    obtain ⟨d, hd, hw⟩ := exists_analyticEmbeddingSignAt A H hU hc hi hp
    rcases hd with rfl | rfl
    · exact Or.inl ⟨hp, hw⟩
    · exact Or.inr ⟨hp, hw⟩
  rcases hconn.subset_or_subset hP hN hdisj hcover with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro c hcA p hp
    exact (h hp.1).2 c hcA hp.2
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro c hcA p hp
    exact (h hp.1).2 c hcA hp.2

end LowDimensionalTopology.Geometry.Surfaces
