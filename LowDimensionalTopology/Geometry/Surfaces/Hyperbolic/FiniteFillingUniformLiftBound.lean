module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingLiftCompactness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.BoundedLiftComplementLength

/-! A single actual native diameter bound for all lifts of a finite filling graph. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane BigOperators

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Finite geodesic filling, without any supplementary boundedness premise,
gives one uniform diameter bound on all actual native complementary chambers. -/
theorem HyperbolicSurfaceModel.exists_uniform_filling_lift_bound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hno : ∀ c : EssentialSimpleCircle X, ¬ range c.val ⊆ (⋃₀ (L : Set (Set X)))ᶜ) :
    ∃ D : ℝ, 0 ≤ D ∧ UniformLiftComplementBound M (⋃₀ (L : Set (Set X))) D := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  let Z := ⋃₀ (L : Set (Set X))
  let A := geodesicComplementComponents (L : Set (Set X))
  have hA : A.Finite := M.finite_intersecting_geodesicComplementComponents L hgeo
  let := hA.fintype
  have hgeo' : ∀ C ∈ (L : Set (Set X)), ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, ht⟩ := hgeo C hC
    exact ⟨q, ht⟩
  have hseed (P : A) : ∃ z : ℍ, M.halfPlaneCover z ∈ P.val ∧ M.halfPlaneCover z ∉ Z := by
    obtain ⟨x, hx, hPx⟩ := P.property
    obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective x
    refine ⟨z, ?_, ?_⟩
    · rw [hz, ← hPx]
      exact mem_connectedComponentIn hx
    · change M.halfPlaneCover z ∈ (⋃₀ (L : Set (Set X)))ᶜ
      rwa [hz]
  choose seed hseedP hseedZ using hseed
  let C (P : A) := connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) (seed P)
  have hcompact (P : A) : IsCompact (closure (C P)) :=
    M.isCompact_closure_filling_lift_component R L hgeo hno ⟨seed P, hseedZ P⟩
  have hdiam (P : A) : ∃ d : ℝ, 0 ≤ d ∧ ∀ u ∈ C P, ∀ v ∈ C P, dist u v ≤ d := by
    obtain ⟨d, hd⟩ := Metric.isBounded_iff.mp ((hcompact P).isBounded.subset subset_closure)
    exact ⟨max 0 d, le_max_left _ _, fun u hu v hv => (hd hu hv).trans (le_max_right _ _)⟩
  choose d hd hdiam using hdiam
  have himage (P : A) : M.halfPlaneCover '' C P = P.val := by
    have hpath := (M.geodesicComplement_open_pathConnected (L : Set (Set X))
      L.finite_toSet hgeo' P.val P.property).2
    have hi := M.halfPlaneCover_component_image P.val hpath ⟨seed P, hseedP P⟩
    obtain ⟨x, _hx, hPx⟩ := P.property
    have he := connectedComponentIn_preimage_connectedComponentIn M.halfPlaneCover
      M.halfPlaneCover_covering.continuous Zᶜ x (seed P) (hPx.symm ▸ hseedP P)
    rw [hPx] at he
    rw [he] at hi
    exact hi
  let D : ℝ := ∑ P : A, d P
  refine ⟨D, Finset.sum_nonneg (fun P _ => hd P), ?_⟩
  intro z hz u hu v hv
  have hz' : M.halfPlaneCover z ∈ Zᶜ := hz
  let P : A := ⟨connectedComponentIn Zᶜ (M.halfPlaneCover z),
    ⟨M.halfPlaneCover z, hz', rfl⟩⟩
  have hpz : M.halfPlaneCover z ∈ P.val := mem_connectedComponentIn hz'
  obtain ⟨w, hw, hwz⟩ := (himage P).symm ▸ hpz
  obtain ⟨g, hg, hgw⟩ := (hp.2.2.2 w z).mp hwz
  have hdeck := (hΓ g).mp hg
  let G := (hSLIsometry g).toHomeomorph
  have hpre : G ⁻¹' (M.halfPlaneCover ⁻¹' Zᶜ) = M.halfPlaneCover ⁻¹' Zᶜ := by
    ext a
    change M.halfPlaneCover (g • a) ∈ Zᶜ ↔ M.halfPlaneCover a ∈ Zᶜ
    rw [hdeck]
  have hfull : G '' (M.halfPlaneCover ⁻¹' Zᶜ) = M.halfPlaneCover ⁻¹' Zᶜ := by
    calc
      G '' (M.halfPlaneCover ⁻¹' Zᶜ) = G '' (G ⁻¹' (M.halfPlaneCover ⁻¹' Zᶜ)) :=
        congrArg (fun S : Set ℍ => G '' S) hpre.symm
      _ = M.halfPlaneCover ⁻¹' Zᶜ := G.image_preimage _
  have hCw : C P = connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) w :=
    connectedComponentIn_eq hw
  have hGU : G '' C P = connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) z := by
    rw [hCw, G.image_connectedComponentIn
      (connectedComponentIn_subset (M.halfPlaneCover ⁻¹' Zᶜ) (seed P) hw), hfull]
    change connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) (g • w) = _
    rw [hgw]
  have hu' : u ∈ G '' C P := hGU.symm ▸ hu
  have hv' : v ∈ G '' C P := hGU.symm ▸ hv
  obtain ⟨a, ha, rfl⟩ := hu'
  obtain ⟨b, hb, rfl⟩ := hv'
  have hdD : d P ≤ D := Finset.single_le_sum (fun Q _ => hd Q) (Finset.mem_univ P)
  exact ((hSLIsometry g).isometry.dist_eq a b).le.trans ((hdiam P a ha b hb).trans hdD)

end LowDimensionalTopology.Geometry.Surfaces
