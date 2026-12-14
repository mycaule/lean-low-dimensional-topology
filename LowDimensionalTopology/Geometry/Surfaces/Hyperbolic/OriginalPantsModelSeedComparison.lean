/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSeedComparison
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel

/-! The same physical path-connected region has actual whole analytic
comparisons between its independent extensions for different ambient
uniformizations and arbitrary seeds. True cover-coordinate changes and
exact stabilizer conjugation preserve every ambient projection point, the
entire open/closed kernels and all original model distances. This is an
existence statement; uniqueness and prescribed cuff labels are separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}

set_option backward.isDefEq.respectTransparency false in
private theorem extension_identity_of_actual_cover_conjugacy
    (M N : HyperbolicSurfaceModel R) (P : Set X)
    (z : M.discCover ⁻¹' P) (w : N.discCover ⁻¹' P)
    (q : complexMobiusGroup) (e : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (he : ∀ u, (e u).val = q.val u.val)
    (hp : ∀ u, N.discCover (e u) = M.discCover u)
    (hC : e '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
      connectedComponentIn (N.discCover ⁻¹' P) w.val)
    (hK : Actions.subgroupConjugate q (pantsNielsenStabilizer M P z) = pantsNielsenStabilizer N P w) :
    ∃ F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N P w,
      RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
        (pantsNielsenExtensionRiemannSurface N P w).toRiemannAtlas F ∧
      (∀ x, pantsNielsenExtensionProjection N P w (F x) = pantsNielsenExtensionProjection M P z x) ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel N P w := by
  let Kz := pantsNielsenStabilizer M P z
  let Kw := pantsNielsenStabilizer N P w
  let Nz := pantsNielsenExtensionModel M P z
  let Nw := pantsNielsenExtensionModel N P w
  let : MulAction Kz extendedUnitDisc := mobiusDomainAction (pantsNielsenExtensionDomain M P z)
  let : MulAction Kw extendedUnitDisc := mobiusDomainAction (pantsNielsenExtensionDomain N P w)
  let φ : Kz ≃* Kw := (Actions.subgroupConjugateEquivalence q Kz).trans (MulEquiv.subgroupCongr hK)
  have hφ (k : Kz) : (φ k).val = q * k.val * q⁻¹ := rfl
  have hequiv (k : Kz) (u : extendedUnitDisc) : e (k • u) = φ k • e u := by
    apply Subtype.ext
    rw [he]
    change q • (k.val • u.val) = (φ k).val • (e u).val
    rw [hφ, he]
    change q • (k.val • u.val) = (q * k.val * q⁻¹) • (q • u.val)
    simp only [mul_smul, inv_smul_smul]
  let F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N P w := by
    apply Homeomorph.Quotient.congr e
    intro a b
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨φ k, (hequiv k b).symm.trans (congrArg e hk)⟩
    · rintro ⟨k, hk⟩
      refine ⟨φ.symm k, ?_⟩
      apply e.injective
      exact (hequiv (φ.symm k) b).trans
        ((congrArg (fun h => h • e b) (φ.apply_symm_apply k)).trans hk)
  have hFcover (u : extendedUnitDisc) : F (Nz.discCover u) = Nw.discCover (e u) := rfl
  have hea : RiemannAnalyticMap discRiemannSurface.toRiemannAtlas discRiemannSurface.toRiemannAtlas e := by
    apply RiemannAnalyticMap.of_comp_localHomeomorph N.discCover_analytic
      N.discCover_covering.isLocalHomeomorph e.continuous
    have hh : N.discCover ∘ e = M.discCover := funext hp
    rw [hh]
    exact M.discCover_analytic
  have hFa : RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
      (pantsNielsenExtensionRiemannSurface N P w).toRiemannAtlas F := by
    apply RiemannAnalyticMap.of_comp_surjective_localHomeomorph Nz.discCover_analytic
      Nz.discCover_covering.isLocalHomeomorph Nz.discCover_surjective F.continuous
    have hh : Nw.discCover ∘ e = F ∘ Nz.discCover := funext (fun u => (hFcover u).symm)
    rw [← hh]
    exact Nw.discCover_analytic.comp hea
  refine ⟨F, hFa, ?_, ?_⟩
  · intro x
    obtain ⟨u, rfl⟩ := Nz.discCover_surjective x
    rw [hFcover, pantsNielsenExtensionProjection_discCover, pantsNielsenExtensionProjection_discCover]
    exact hp u
  · rw [← pantsNielsenExtensionModel_component_image M P z,
      ← pantsNielsenExtensionModel_component_image N P w]
    calc
      F '' (Nz.discCover '' connectedComponentIn (M.discCover ⁻¹' P) z.val) =
          Nw.discCover '' (e '' connectedComponentIn (M.discCover ⁻¹' P) z.val) := by
        rw [image_image, image_image]
        exact congrArg (fun f => f '' connectedComponentIn (M.discCover ⁻¹' P) z.val) (funext hFcover)
      _ = Nw.discCover '' connectedComponentIn (N.discCover ⁻¹' P) w.val := congrArg _ hC

set_option backward.isDefEq.respectTransparency false in
/-- The same actual path-connected region has comparable whole
extensions for any two given ambient models and any two original seeds.
The actual comparison preserves every ambient projection point, the entire
open/closed kernels, both actual atlases, and all original model distances. -/
theorem pantsNielsenModelSeedChange_exists_analytic_isometry
    (M N : HyperbolicSurfaceModel R) (P : Set X) (hP : IsPathConnected P)
    (z : M.discCover ⁻¹' P) (w : N.discCover ⁻¹' P) :
    ∃ F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N P w,
      RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
        (pantsNielsenExtensionRiemannSurface N P w).toRiemannAtlas F ∧
      (∀ x, pantsNielsenExtensionProjection N P w (F x) = pantsNielsenExtensionProjection M P z x) ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel N P w ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel N P w) ∧
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ u, (pantsNielsenExtensionModel N P w).halfPlaneCover (A • u) =
          F ((pantsNielsenExtensionModel M P z).halfPlaneCover u)) ∧
        ∀ x y, (pantsNielsenExtensionModel N P w).distance (F x) (F y) =
          (pantsNielsenExtensionModel M P z).distance x y := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hq⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨U, hU⟩ := R.exists_covering_realSL hp hq
  have hhalf (u : ℍ) : N.halfPlaneCover u = M.halfPlaneCover (U⁻¹ • u) := by
    simpa only [smul_inv_smul] using hU (U⁻¹ • u)
  let e := originalSLDiscHomeomorph U
  let q := discCayleyMobius U
  have he (u : extendedUnitDisc) : (e u).val = q.val u.val := originalSLDiscHomeomorph_coe U u
  have hdisc (u : extendedUnitDisc) : N.discCover (e u) = M.discCover u :=
    M.discCover_coordinate_square N U hhalf u
  let z' : N.discCover ⁻¹' P := ⟨e z.val, by
    change N.discCover (e z.val) ∈ P
    rw [hdisc]
    exact z.property⟩
  have hpre : e '' (M.discCover ⁻¹' P) = N.discCover ⁻¹' P := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change N.discCover (e v) ∈ P
      rwa [hdisc]
    · intro hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      change M.discCover (e.symm u) ∈ P
      rw [← hdisc, e.apply_symm_apply]
      exact hu
  have hC : e '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
      connectedComponentIn (N.discCover ⁻¹' P) z'.val := by
    rw [e.image_connectedComponentIn z.property, hpre]
  have hS : q.val '' pantsNielsenLiftCarrier M P z = pantsNielsenLiftCarrier N P z' := by
    change q.val '' (Subtype.val '' connectedComponentIn (M.discCover ⁻¹' P) z.val) = _
    have hh : q.val '' (Subtype.val '' connectedComponentIn (M.discCover ⁻¹' P) z.val) =
        Subtype.val '' (e '' connectedComponentIn (M.discCover ⁻¹' P) z.val) := by
      rw [image_image, image_image]
      exact congrArg (fun f => f '' connectedComponentIn (M.discCover ⁻¹' P) z.val) (funext fun u => (he u).symm)
    rw [hh, hC]
    rfl
  let S : MobiusStableSubset (unitDiscMobiusInvariantDomain M.group M.invariant) :=
    ⟨pantsNielsenLiftCarrier M P z, pantsNielsenLiftCarrier_subset M P z,
      pantsNielsenLiftCarrier_stable M P z⟩
  have hK := S.conjugate_stabilizer q
  change mobiusSetStabilizer (Actions.subgroupConjugate q M.group)
      (q.val '' pantsNielsenLiftCarrier M P z) =
    Actions.subgroupConjugate q (pantsNielsenStabilizer M P z) at hK
  rw [← M.group_conjugation_of_halfPlaneCover N U hhalf, hS] at hK
  obtain ⟨F₀, hF₀, hp₀, hK₀⟩ := extension_identity_of_actual_cover_conjugacy M N P z z' q e he hdisc hC hK.symm
  obtain ⟨F₁, hF₁, hp₁, hK₁, _hcl₁, _A₁, _hcover₁, _hmetric₁⟩ :=
    pantsNielsenSeedChange_exists_analytic_isometry N P hP z' w
  let F := F₀.trans F₁
  have hFa : RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
      (pantsNielsenExtensionRiemannSurface N P w).toRiemannAtlas F := hF₁.comp hF₀
  have hkernel : F '' pantsNielsenKernel M P z = pantsNielsenKernel N P w := by
    change (F₁ ∘ F₀) '' _ = _
    rw [image_comp, hK₀, hK₁]
  obtain ⟨A, hA⟩ := (pantsNielsenExtensionModel M P z).exists_analyticHomeomorph_realSL
    (pantsNielsenExtensionModel N P w) F hFa
  refine ⟨F, hFa, fun x => (hp₁ (F₀ x)).trans (hp₀ x), hkernel, ?_, A, hA,
    (pantsNielsenExtensionModel M P z).analyticHomeomorph_distance
      (pantsNielsenExtensionModel N P w) F hFa⟩
  rw [F.image_closure, hkernel]

end LowDimensionalTopology.Geometry.Surfaces
