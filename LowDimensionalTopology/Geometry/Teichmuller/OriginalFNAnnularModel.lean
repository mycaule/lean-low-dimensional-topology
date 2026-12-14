module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionTransport

/-! Normalize the actual intrinsic pants model stored in the given FN
realization to a whole original annular quotient. The existing independent
model, all three intrinsic copies, and any complete target cuff labels are
retained through the actual comparison and its genuine SL covering square. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces

/-- A whole homeomorphism determines an actual permutation between two
complete three-component frontier enumerations. The source labels are retained. -/
theorem frontier_component_labels_permutation
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (P : Set X) (U : Set Y) (he : e '' P = U)
    (L : Fin 3 → Set X) (T : Fin 3 → Set Y) (hL : Function.Injective L)
    (hLall : range L = {V | ∃ x ∈ frontier P, connectedComponentIn (frontier P) x = V})
    (hTall : range T = {V | ∃ y ∈ frontier U, connectedComponentIn (frontier U) y = V}) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, e '' L i = T (σ i) := by
  have hchoices (i : Fin 3) : ∃ j : Fin 3, e '' L i = T j := by
    have hi : L i ∈ {V | ∃ x ∈ frontier P, connectedComponentIn (frontier P) x = V} :=
      hLall ▸ mem_range_self i
    have hm := mem_image_of_mem (fun V : Set X => e '' V) hi
    rw [frontier_component_census_image, he, ← hTall] at hm
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, hj.symm⟩
  choose σ hσ using hchoices
  have hinj : Function.Injective σ := by
    intro i j hij
    apply hL
    apply Set.image_injective.mpr e.injective
    rw [hσ i, hσ j, hij]
  exact ⟨Equiv.ofBijective σ ⟨hinj, Finite.surjective_of_injective hinj⟩, hσ⟩

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- Every given intrinsic FN model admits an actual whole annular
comparison, with its true SL lift, original metric and all original cuff
labels. The annular geometry is a conclusion, not a supplied normalization. -/
theorem OriginalFNIntrinsicPants.exists_annular_whole_model
    (D : OriginalFNIntrinsicPants M C globalCuff) :
    ∃ E r x : ℝ, ∃ hE : 1 < E, ∃ hr : 0 < r,
      ∃ hin : 1 + r < x, ∃ hout : x + r < E,
      let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
      let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
      let N := threeBoundaryQuotientModel G
        (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
      ∃ (f : D.Extension ≃ₜ MobiusDomainQuotient G.domain)
        (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
        RiemannAnalyticMap D.riemannSurface.toRiemannAtlas
          (threeBoundaryQuotientRiemannSurface G).toRiemannAtlas f ∧
        f '' D.kernel = threeBoundaryOpenCore G hNE ∧
        f '' closure D.kernel = closure (threeBoundaryOpenCore G hNE) ∧
        (∀ u : ℍ, N.halfPlaneCover (A • u) = f (D.model.halfPlaneCover u)) ∧
        (∀ u v, N.distance (f u) (f v) = D.model.distance u v) ∧
        ∀ T : Fin 3 → Set (MobiusDomainQuotient G.domain),
          range T = {V | ∃ y ∈ frontier (threeBoundaryOpenCore G hNE),
            connectedComponentIn (frontier (threeBoundaryOpenCore G hNE)) y = V} →
          ∃ σ : Equiv.Perm (Fin 3), ∀ i, f '' range (D.cuff i).curve = T (σ i) := by
  obtain ⟨E, r, x, hE, hr, hin, hout, f, hf, hfk⟩ :=
    originalPants_exists_annular_whole_equivalence M C D.pants D.seed
  let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let N := threeBoundaryQuotientModel G
    (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
  obtain ⟨A, hA⟩ := D.model.exists_analyticHomeomorph_realSL N f hf
  refine ⟨E, r, x, hE, hr, hin, hout, f, A, hf, hfk, ?_, hA, ?_, ?_⟩
  · rw [f.image_closure, hfk]
  · exact D.model.analyticHomeomorph_distance N f hf
  · intro T hT
    exact frontier_component_labels_permutation f D.kernel (threeBoundaryOpenCore G hNE) hfk
      (fun i => range (D.cuff i).curve) T D.distinct D.frontier_census hT

end LowDimensionalTopology.Geometry.Teichmuller
