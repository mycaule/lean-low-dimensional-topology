module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCollarDisjoint
/-! Canonical trace strips for every original embedded period circle.
This extracts the already-used canonical-fiber and genuine deck-transport
proofs from the original pants-boundary layer. The original pants/frontier
APIs remain wrappers, while actual projected ambient cuffs can use the same
trace isolation without an additional pants-boundary certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Pointwise
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian
variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

theorem OriginalClosedGeodesic.exists_canonical_trace_strip
    (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val)^2),
      A ∈ Γ ∧ LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      IsOpen (hCanonicalRegion A) ∧
      (hHyperbolicAxis A hA ht).carrier ⊆ hCanonicalRegion A ∧
      hCanonicalRegion A ∩ M.halfPlaneCover ⁻¹' range q.curve =
        (hHyperbolicAxis A hA ht).carrier := by
  obtain ⟨A, hA, ht, hAΓ, hcov, hs, hfib⟩ :=
    q.exists_canonical_collar_fibers_of_circle_injective hp hq
  let L := hHyperbolicAxis A hA ht
  have hLN : L.carrier ⊆ hCanonicalRegion A := by
    intro u hu
    obtain ⟨v, hv, he⟩ := nativeHyperbolicAxisSphere_subset_canonical A hs.2.1 ⟨u, hu, rfl⟩
    exact halfPlaneBoundaryPoint_injective he ▸ hv
  have haxis := q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  refine ⟨A, hA, ht, hAΓ, hcov, haxis,
    hCanonicalRegion_isOpen A (by intro h; rw [h] at ht; norm_num at ht), hLN, ?_⟩
  apply subset_antisymm
  · rintro u ⟨hu, huf⟩
    rw [haxis] at huf
    obtain ⟨v, hv, hpvu⟩ := huf
    obtain ⟨n, rfl⟩ := (hfib v (hLN hv) u hu).mp hpvu
    let H := MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℝ) L.carrier
    have hAH : A ∈ H := hHyperbolicAxis_invariant A hA ht
    exact (H.zpow_mem hAH n) ▸ mem_image_of_mem (A ^ n • ·) hv
  · intro u hu
    exact ⟨hLN hu, haxis.symm ▸ ⟨u, hu, rfl⟩⟩


theorem HyperbolicSurfaceModel.transport_isolated_covering_line
    (M : HyperbolicSurfaceModel R) (Q T : Set X)
    (L₀ : HalfPlaneLine) (haxis : Q = M.halfPlaneCover '' L₀.carrier)
    (O₀ : Set ℍ) (hO₀ : IsOpen O₀) (hL₀ : L₀.carrier ⊆ O₀)
    (hfront : O₀ ∩ M.halfPlaneCover ⁻¹' T = L₀.carrier)
    (u : ℍ) (hu : M.halfPlaneCover u ∈ Q) :
    ∃ (L : HalfPlaneLine) (O : Set ℍ), IsOpen O ∧ u ∈ O ∧
      L.carrier ⊆ O ∧ O ∩ M.halfPlaneCover ⁻¹' T = L.carrier := by
  rw [haxis] at hu
  obtain ⟨v, hv, hpvu⟩ := hu
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hpvu
  have hdeckg := (hΓ g).mp hg
  let G := (hSLIsometry g).toHomeomorph
  let L := L₀.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ g)
  have hL : L.carrier = G '' L₀.carrier := L₀.realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ g)
  have hpre : G ⁻¹' (M.halfPlaneCover ⁻¹' T) = M.halfPlaneCover ⁻¹' T := by
    ext w
    change M.halfPlaneCover (g • w) ∈ T ↔ M.halfPlaneCover w ∈ T
    rw [hdeckg]
  have hGV : G '' (M.halfPlaneCover ⁻¹' T) = M.halfPlaneCover ⁻¹' T := by
    have h := G.image_preimage (M.halfPlaneCover ⁻¹' T)
    rwa [hpre] at h
  refine ⟨L, G '' O₀, G.isOpenMap _ hO₀, ⟨v, hL₀ hv, hgv⟩, ?_, ?_⟩
  · rw [hL]
    exact image_mono hL₀
  · calc
      G '' O₀ ∩ M.halfPlaneCover ⁻¹' T = G '' (O₀ ∩ M.halfPlaneCover ⁻¹' T) := by
        rw [image_inter G.injective, hGV]
      _ = G '' L₀.carrier := congrArg (fun S => G '' S) hfront
      _ = L.carrier := hL.symm

theorem OriginalClosedGeodesic.trace_preimage_isolated_line
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (u : ℍ) (hu : M.halfPlaneCover u ∈ range q.curve) :
    ∃ (L : HalfPlaneLine) (O : Set ℍ), IsOpen O ∧ u ∈ O ∧
      L.carrier ⊆ O ∧ O ∩ M.halfPlaneCover ⁻¹' range q.curve = L.carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, _hAΓ, _hcov, haxis, hO, hLO, htrace⟩ := q.exists_canonical_trace_strip hp hq
  exact M.transport_isolated_covering_line (range q.curve) (range q.curve)
    (hHyperbolicAxis A hA ht) haxis (hCanonicalRegion A) hO hLO htrace u hu

end LowDimensionalTopology.Geometry.Surfaces
