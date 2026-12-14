module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionCoverComparison
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AnalyticOrientation

/-!
# Analyticity and orientation of the actual Nielsen comparison seed

The lifted retraction comparison is analytic on the lifted original interior,
using the given interior equivalences and the actual analytic covering sheets.
A real fractional-linear isometry complex differentiable at one point has
positive determinant: its real derivative agrees with a complex-linear map,
whose determinant is nonnegative, whereas the negative branch has negative
real determinant. Thus the original data give a genuine globally analytic
half-plane isometry agreeing with the actual lift on a nonempty open ball.
No global analyticity of the retraction or its continuous lift is asserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold ContDiff Topology



namespace LowDimensionalTopology.Geometry.Surfaces

variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {input : OriginalBorderedHyperbolicInput U A}
  {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
  {M : HyperbolicSurfaceModel RY} {N : HyperbolicSurfaceModel RZ}
  (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N)

/-- The genuine lift is complex differentiable at every point over the
same original interior, without analyticity of the global retraction. -/
theorem OriginalNielsenExtension.retractionMap_halfPlane_lift_mdifferentiableAt
    (F : C(ℍ, ℍ))
    (hF : ∀ z, N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z))
    (a : ℍ) (ha : M.halfPlaneCover a ∈ D.interiorOpen) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F a := by
  let := RY.toRiemannAtlas.toChartedSpace
  let := RY.toRiemannAtlas.isManifold
  let := RZ.toRiemannAtlas.toChartedSpace
  let := RZ.toRiemannAtlas.isManifold
  let V : TopologicalSpace.Opens ℍ :=
    ⟨M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y),
      D.interiorOpen.isOpen.preimage M.halfPlaneCover_covering.continuous⟩
  let G : V → D.interiorOpen := fun z => ⟨M.halfPlaneCover z.val, z.property⟩
  have hM : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω M.halfPlaneCover := by
    obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
    exact LiZhongQC.k22u_mdifferentiable_contMDiff hp.2.1
  have hMG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (Subtype.val ∘ G) := by
    exact (hM.of_le (by simp)).comp contMDiff_subtype_val
  have hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ G :=
    (ContMDiff.subtypeVal_comp_iff D.interiorOpen G).mp hMG
  have hK := (D.interiorComparison_analytic E).contMDiff_ofManifold
  have hcomp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun z : V => D.retractionMap E (M.halfPlaneCover z.val)) := by
    have h := contMDiff_subtype_val.comp ((hK.of_le (by simp)).comp hG)
    convert h using 1
    funext z
    exact D.retractionMap_interior E (G z)
  have hcompA := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff (hcomp.mdifferentiable (by simp)))
  rw [RiemannAtlas.ofManifold_toChartedSpace RZ.toRiemannAtlas] at hcompA
  have hFA : RiemannAnalyticMap (RiemannAtlas.ofManifold V) (RiemannAtlas.ofManifold ℍ)
      (fun z : V => F z.val) := by
    apply RiemannAnalyticMap.of_comp_localHomeomorph N.halfPlaneCover_analytic
      N.halfPlaneCover_covering.isLocalHomeomorph (F.continuous.comp continuous_subtype_val)
    have he : (N.halfPlaneCover ∘ fun z : V => F z.val) =
        (fun z : V => D.retractionMap E (M.halfPlaneCover z.val)) := funext fun z => hF z.val
    change RiemannAnalyticMap (RiemannAtlas.ofManifold V) RZ.toRiemannAtlas
      (N.halfPlaneCover ∘ fun z : V => F z.val)
    rw [he]
    exact hcompA
  have hAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F a :=
    (contMDiffAt_subtype_iff (x := (⟨a, ha⟩ : V))).mp
      (hFA.contMDiff_ofManifold.contMDiffAt (x := (⟨a, ha⟩ : V)))
  exact hAt.mdifferentiableAt (by simp)

/-- The original data supply a globally analytic positive real matrix
isometry with the same actual lifted comparison germ and its actual deck homomorphism. -/
theorem OriginalNielsenExtension.exists_retractionMap_lift_analytic_realGL_germ :
    ∃ F : C(ℍ, ℍ),
      (∀ z, N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z)) ∧
      (∃ φ : deck M.halfPlaneCover →* deck N.halfPlaneCover,
        ∀ g z, F (g • z) = φ g • F z) ∧
      ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
        RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
          (fun z : ℍ => g • z) ∧
        ∃ a : ℍ, ∃ r : ℝ, 0 < r ∧ M.halfPlaneCover a ∈ D.interiorOpen ∧
          ∀ x ∈ Metric.ball a r, g • x = F x := by
  obtain ⟨F, hF, hφ, g, a, r, hr, ha, hg⟩ := D.exists_retractionMap_lift_realGL_germ E
  have heq : (fun z : ℍ => g • z) =ᶠ[𝓝 a] F :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds a hr) hg
  have hga : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => g • z) a :=
    (D.retractionMap_halfPlane_lift_mdifferentiableAt E F hF a ha).congr_of_eventuallyEq heq
  have hdet := Hyperbolic.realGL_det_pos_of_mdifferentiableAt_smul g a hga
  have hglobal := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff (UpperHalfPlane.mdifferentiable_smul hdet))
  exact ⟨F, hF, hφ, g, hdet, hglobal, a, r, hr, ha, hg⟩

end LowDimensionalTopology.Geometry.Surfaces
