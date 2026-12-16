module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionGlobalLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtension

/-!
# Existence of comparison maps of two given original Nielsen extensions

The global half-plane isometry matches the actual fibers of the two different
covers. Descending through those quotient maps yields a homeomorphism of the
original bases. Nearest lifts give its metric equality, analytic covering
descent gives both original-atlas analytic maps, and the original interior's
closure forces agreement at every original boundary point as well.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {input : OriginalBorderedHyperbolicInput U A}
  {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
  {M : HyperbolicSurfaceModel RY} {N : HyperbolicSurfaceModel RZ}
  (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N)

theorem OriginalNielsenExtension.exists_homeomorph_realGL_cover :
    ∃ (J : Y ≃ₜ Z) (g : GL (Fin 2) ℝ), 0 < g.det.val ∧
      RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
        (fun z : ℍ => g • z) ∧
      (∀ z, J (M.halfPlaneCover z) = N.halfPlaneCover (g • z)) ∧
      (∀ y : D.interiorOpen, J y.val = ((D.interiorComparison E) y).val) := by
  obtain ⟨g, hpos, hGA, hcore, hiff⟩ := D.exists_analytic_realGL_cover_fiber_iff E
  let G : ℍ ≃ₜ ℍ :=
    { toFun := (g • ·)
      invFun := (g⁻¹ • ·)
      left_inv := inv_smul_smul g
      right_inv := smul_inv_smul g
      continuous_toFun := (realGL_isometry g).continuous
      continuous_invFun := (realGL_isometry g⁻¹).continuous }
  let p : C(ℍ, Y) := ⟨M.halfPlaneCover, M.halfPlaneCover_covering.continuous⟩
  let qG : C(ℍ, Z) := ⟨N.halfPlaneCover ∘ G,
    N.halfPlaneCover_covering.continuous.comp G.continuous⟩
  have hp : Topology.IsQuotientMap p := M.halfPlaneCover_covering.isQuotientMap
    M.halfPlaneCover_surjective
  have hqG : Topology.IsQuotientMap qG :=
    (N.halfPlaneCover_covering.isQuotientMap N.halfPlaneCover_surjective).comp G.isQuotientMap
  let Q : Quotient (Setoid.ker p) ≃ₜ Quotient (Setoid.ker qG) :=
    Homeomorph.Quotient.congrRight hiff
  let J : Y ≃ₜ Z := hp.homeomorph.symm.trans (Q.trans hqG.homeomorph)
  have hproj (z : ℍ) : J (M.halfPlaneCover z) = N.halfPlaneCover (g • z) := by
    change hqG.homeomorph (Q (hp.homeomorph.symm (p z))) = qG z
    rw [← show hp.homeomorph (Quotient.mk _ z) = p z from rfl,
      hp.homeomorph.symm_apply_apply]
    rfl
  refine ⟨J, g, hpos, hGA, hproj, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective y.val
  rw [← hz, hproj, hcore z (hz.symm ▸ y.property), hz]
  exact D.retractionMap_interior E y

theorem OriginalNielsenExtension.isometry_of_realGL_cover
    (J : Y ≃ₜ Z) (g : GL (Fin 2) ℝ)
    (hproj : ∀ z, J (M.halfPlaneCover z) = N.halfPlaneCover (g • z)) :
    letI := D.metric.replaceTopology D.topology_eq
    letI := E.metric.replaceTopology E.topology_eq
    Isometry J := by
  have hdist (y₁ y₂ : Y) : N.distance (J y₁) (J y₂) = M.distance y₁ y₂ := by
    obtain ⟨x, rfl⟩ := M.halfPlaneCover_surjective y₁
    apply le_antisymm
    · obtain ⟨z, hz, hd⟩ := M.exists_distance_realizing_halfPlane_lift x y₂
      calc
        N.distance (J (M.halfPlaneCover x)) (J y₂) =
            N.distance (N.halfPlaneCover (g • x)) (N.halfPlaneCover (g • z)) := by
          rw [← hproj x, ← hproj z, hz]
        _ ≤ dist (g • x) (g • z) := N.distance_halfPlaneCover_le _ _
        _ = dist x z := (realGL_isometry g).dist_eq x z
        _ = M.distance (M.halfPlaneCover x) y₂ := hd.symm
    · obtain ⟨w, hw, hd⟩ := N.exists_distance_realizing_halfPlane_lift (g • x) (J y₂)
      let z : ℍ := g⁻¹ • w
      have hgz : g • z = w := smul_inv_smul g w
      have hz : M.halfPlaneCover z = y₂ := J.injective (by rw [hproj, hgz, hw])
      calc
        M.distance (M.halfPlaneCover x) y₂ =
            M.distance (M.halfPlaneCover x) (M.halfPlaneCover z) := by rw [hz]
        _ ≤ dist x z := M.distance_halfPlaneCover_le _ _
        _ = dist (g • x) w := by rw [← hgz, (realGL_isometry g).dist_eq]
        _ = N.distance (J (M.halfPlaneCover x)) (J y₂) := by rw [hproj]; exact hd.symm
  let := D.metric.replaceTopology D.topology_eq
  let := E.metric.replaceTopology E.topology_eq
  intro y₁ y₂
  rw [D.edist_eq_model_distance, E.edist_eq_model_distance, hdist]

/-- The original two bases admit an actual analytic isometric comparison fixing
all points of the original bordered surface, including its boundary. -/
theorem OriginalNielsenExtension.exists_comparison :
    ∃ J : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E J := by
  obtain ⟨J, g, _hpos, hGA, hproj, hcore⟩ := D.exists_homeomorph_realGL_cover E
  have hJA : RiemannAnalyticMap RY.toRiemannAtlas RZ.toRiemannAtlas J := by
    apply RiemannAnalyticMap.of_comp_surjective_localHomeomorph M.halfPlaneCover_analytic
      M.halfPlaneCover_covering.isLocalHomeomorph M.halfPlaneCover_surjective J.continuous
    have he : (J : Y → Z) ∘ M.halfPlaneCover = N.halfPlaneCover ∘ (fun z : ℍ => g • z) :=
      funext hproj
    rw [he]
    exact N.halfPlaneCover_analytic.comp hGA
  exact ⟨J, D.isometry_of_realGL_cover E J g hproj, hJA,
    riemannAnalyticMap_homeomorph_symm J hJA,
    D.fixes_original_of_eqOn_interior E ⟨J, J.continuous⟩ hcore⟩

theorem OriginalNielsenExtension.existsUnique_comparison :
    ∃! J : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E J :=
  (D.existsUnique_comparison_iff_exists E).mpr (D.exists_comparison E)

/-- The original quantified uniqueness contract, including comparison existence
between arbitrary two given extensions of the same original bordered input. -/
theorem originalBorderedNielsenExtensionUniqueness :
    ∀ (S : Type) (tS : TopologicalSpace S),
      letI := tS
      ∀ (U : TopologicalSpace.Opens S) (A : RiemannAtlas U)
        (input : OriginalBorderedHyperbolicInput U A),
        ∀ (Y : Type) (tY : TopologicalSpace Y),
          letI := tY
          ∀ (RY : RiemannSurface Y) (M : HyperbolicSurfaceModel RY)
            (D : OriginalNielsenExtension input M),
            ∀ (Z : Type) (tZ : TopologicalSpace Z),
              letI := tZ
              ∀ (RZ : RiemannSurface Z) (N : HyperbolicSurfaceModel RZ)
                (E : OriginalNielsenExtension input N),
                ∃! J : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E J := by
  intro S tS U A input Y tY RY M D Z tZ RZ N E
  exact D.existsUnique_comparison E

end LowDimensionalTopology.Geometry.Surfaces
