module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting
public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.EuclideanQuotientSurfaces

/-! Two actual analytic open embeddings from the same atlas give a true
analytic coordinate comparison in both directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- An analytic plane coordinate and an analytic embedding into an original
surface provide a genuine open partial chart, with its exact image formula. -/
theorem exists_analytic_chart_of_open_embeddings
    {T X : Type} [TopologicalSpace T] [TopologicalSpace X] [Nonempty T]
    (A : RiemannAtlas T) (R : RiemannAtlas X)
    (F : T → ℂ) (G : T → X)
    (hF : IsOpenEmbedding F) (hG : IsOpenEmbedding G)
    (hFa : RiemannAnalyticMap A complexPlaneRiemannSurface.toRiemannAtlas F)
    (hGa : RiemannAnalyticMap A R G) :
    ∃ e : OpenPartialHomeomorph ℂ X,
      e.source = range F ∧ e.target = range G ∧ (∀ x : T, e (F x) = G x) ∧
      (∀ c ∈ R.charts, AnalyticOnNhd ℂ (e.trans c) (e.trans c).source) ∧
      (∀ c ∈ R.charts, AnalyticOnNhd ℂ (c.symm.trans e.symm) (c.symm.trans e.symm).source) := by
  let f := hF.toOpenPartialHomeomorph F
  let g := hG.toOpenPartialHomeomorph G
  let e := f.symm.trans g
  let B := complexPlaneRiemannSurface.toRiemannAtlas.liftLocalHomeomorph F hF.isLocalHomeomorph
  have hBa : RiemannAnalyticMap B complexPlaneRiemannSurface.toRiemannAtlas F :=
    complexPlaneRiemannSurface.toRiemannAtlas.liftLocalHomeomorph_projection_analytic _ _
  have hid : RiemannAnalyticMap B A (id : T → T) :=
    RiemannAnalyticMap.of_comp_localHomeomorph hFa hF.isLocalHomeomorph continuous_id hBa
  have hGB : RiemannAnalyticMap B R G := hGa.comp hid
  have hfB : f ∈ B.charts := by
    change f ∈ coveringLiftedCharts complexPlaneRiemannSurface.toRiemannAtlas F
    refine ⟨f, rfl, OpenPartialHomeomorph.refl ℂ, ?_, ?_⟩
    · exact mem_singleton _
    · simp
  have hforward : ∀ c ∈ R.charts, AnalyticOnNhd ℂ (e.trans c) (e.trans c).source := by
    intro c hc
    apply AnalyticOnNhd.congr (e.trans c).open_source
      ((hGB.2 f hfB c hc).mono ?_)
    · intro z _hz
      rfl
    · intro z hz
      exact ⟨hz.1.1, hz.2⟩
  refine ⟨e, ?_, ?_, ?_, hforward, ?_⟩
  · change f.target ∩ f.symm ⁻¹' g.source = range F
    simp [f, g]
  · change g.target ∩ g.symm ⁻¹' f.symm.target = range G
    simp [f, g]
  · intro x
    change G (f.symm (F x)) = G x
    exact congrArg G (f.left_inv (mem_univ x))
  · intro c hc
    exact openPartialHomeomorph_analytic_inverse (e.trans c) (hforward c hc)

end LowDimensionalTopology.Geometry.Surfaces
