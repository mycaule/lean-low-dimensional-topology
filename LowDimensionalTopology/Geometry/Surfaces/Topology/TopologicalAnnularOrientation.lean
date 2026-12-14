/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveAnnularCoordinateCharts
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticChartWindingTransport
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.PlaneEmbeddingWindingSign

/-!
# Choosing the positive transverse direction of a topological annulus

Actual plane embeddings have winding sign one or minus one. Analytic target
chart changes retain that sign, and moving a point inside an injective
coordinate neighborhood retains it as well. Connectedness of the open
transverse-angular strip therefore chooses one sign for the whole annulus.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped unitInterval Real ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis LiZhongQC

private def annularStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

private theorem annularStrip_isOpen : IsOpen annularStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private theorem annularStrip_isPreconnected : IsPreconnected annularStrip := by
  have hc : Convex ℝ annularStrip := (convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm
  exact hc.isPreconnected

private theorem mem_annularCoordinateDomain (p : ℂ) (hp : p ∈ annularStrip) :
    p ∈ originalAnnularCoordinateDomain p.im :=
  ⟨hp.1, hp.2, isLocalHomeomorph_circleExp.self_mem_localInverseAt_target⟩

private def annularSignAt
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (p : ℂ) (d : ℤ) : Prop :=
  ∀ χ ∈ R.toRiemannAtlas.charts, originalAnnularCoordinatePlane e p ∈ χ.source →
    HasLocalWindingAt (χ ∘ originalAnnularCoordinatePlane e) p d

private theorem annularSignAt_of_chart
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (p : ℂ) (hp : p ∈ annularStrip) {d : ℤ} (hd : d = 1 ∨ d = -1)
    (χ : OpenPartialHomeomorph X ℂ) (hχ : χ ∈ R.toRiemannAtlas.charts)
    (hpχ : originalAnnularCoordinatePlane e p ∈ χ.source)
    (hw : HasLocalWindingAt (χ ∘ originalAnnularCoordinatePlane e) p d) :
    annularSignAt R e p d := by
  intro ψ hψ hpψ
  apply localWindingSign_change_analytic_chart R.toRiemannAtlas
    (originalAnnularCoordinatePlane e) (originalAnnularCoordinateDomain_isOpen p.im)
    (originalAnnularCoordinatePlane_continuous he.continuous).continuousOn
    χ ψ hχ hψ ?_ (mem_annularCoordinateDomain p hp) hpχ hpψ hd hw
  intro z hz w hw' heq
  exact originalAnnularCoordinatePlane_injOn he.isEmbedding.injective p.im hz.1 hw'.1
    (χ.injOn hz.2 hw'.2 heq)

private theorem exists_annularSignAt
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (p : ℂ) (hp : p ∈ annularStrip) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ annularSignAt R e p d := by
  obtain ⟨χ, hχ, hpχ⟩ := R.toRiemannAtlas.cover (originalAnnularCoordinatePlane e p)
  let P := originalAnnularCoordinateChart e he p.im χ
  have hpP : p ∈ P.source := ⟨mem_annularCoordinateDomain p hp, hpχ⟩
  obtain ⟨d, hd, hw⟩ := exists_localWindingSign_of_embedding P.open_source P.continuousOn P.injOn hpP
  exact ⟨d, hd, annularSignAt_of_chart R e he p hp hd χ hχ hpχ hw⟩

private theorem annularSignAt_eventually
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    {p : ℂ} (hp : p ∈ annularStrip) {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hw : annularSignAt R e p d) : ∀ᶠ q in 𝓝 p, annularSignAt R e q d := by
  obtain ⟨χ, hχ, hpχ⟩ := R.toRiemannAtlas.cover (originalAnnularCoordinatePlane e p)
  let P := originalAnnularCoordinateChart e he p.im χ
  have hpP : p ∈ P.source := ⟨mem_annularCoordinateDomain p hp, hpχ⟩
  have hwind : HasLocalWindingAt P p d := hw χ hχ hpχ
  filter_upwards [hwind.eventually P.open_source hpP P.continuousOn P.injOn,
    P.open_source.mem_nhds hpP] with q hq hqP
  have hqstrip : q ∈ annularStrip := ⟨hqP.1.1, hqP.1.2.1⟩
  exact annularSignAt_of_chart R e he q hqstrip hd χ hχ hqP.2 hq

private theorem annularSignAt_unique
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    {p : ℂ} (hp : p ∈ annularStrip) {d f : ℤ}
    (hd : annularSignAt R e p d) (hf : annularSignAt R e p f) : d = f := by
  obtain ⟨χ, hχ, hpχ⟩ := R.toRiemannAtlas.cover (originalAnnularCoordinatePlane e p)
  let P := originalAnnularCoordinateChart e he p.im χ
  have hpP : p ∈ P.source := ⟨mem_annularCoordinateDomain p hp, hpχ⟩
  exact (hd χ hχ hpχ).unique (hf χ hχ hpχ) P.open_source hpP P.continuousOn P.injOn

/-- A closed topological annular embedding has one fixed winding sign
on all of its actual transverse-angular coordinate branches. -/
theorem exists_uniform_annularWindingSign
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∀ p : ℂ, 0 < p.re → p.re < 1 →
        ∀ χ ∈ R.toRiemannAtlas.charts, originalAnnularCoordinatePlane e p ∈ χ.source →
          HasLocalWindingAt (χ ∘ originalAnnularCoordinatePlane e) p d := by
  let P := {p : ℂ | p ∈ annularStrip ∧ annularSignAt R e p 1}
  let N := {p : ℂ | p ∈ annularStrip ∧ annularSignAt R e p (-1)}
  have hopen (d : ℤ) (hd : d = 1 ∨ d = -1) :
      IsOpen {p : ℂ | p ∈ annularStrip ∧ annularSignAt R e p d} := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    filter_upwards [annularStrip_isOpen.mem_nhds hp.1,
      annularSignAt_eventually R e he hp.1 hd hp.2] with q hq hq'
    exact ⟨hq, hq'⟩
  have hP : IsOpen P := hopen 1 (Or.inl rfl)
  have hN : IsOpen N := hopen (-1) (Or.inr rfl)
  have hdisj : Disjoint P N := by
    rw [disjoint_left]
    intro p hp hn
    have heq := annularSignAt_unique R e he hp.1 hp.2 hn.2
    norm_num at heq
  have hcover : annularStrip ⊆ P ∪ N := by
    intro p hp
    obtain ⟨d, hd, hw⟩ := exists_annularSignAt R e he p hp
    rcases hd with rfl | rfl
    · exact Or.inl ⟨hp, hw⟩
    · exact Or.inr ⟨hp, hw⟩
  rcases annularStrip_isPreconnected.subset_or_subset hP hN hdisj hcover with h | h
  · exact ⟨1, Or.inl rfl, fun p hp hp' => (h ⟨hp, hp'⟩).2⟩
  · exact ⟨-1, Or.inr rfl, fun p hp hp' => (h ⟨hp, hp'⟩).2⟩

end LowDimensionalTopology.Geometry.Surfaces
