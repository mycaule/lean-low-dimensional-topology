/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalOwnPantsKernelNormalization
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.OriginalPantsUniquenessOfKernelNormalization
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Identical whole covering projections retain each actual simple cuff
trace and full BV length in either model of the unchanged original atlas. -/
theorem OriginalClosedGeodesic.exists_same_cover_model
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (N : HyperbolicSurfaceModel R)
    (hcover : ∀ w : ℍ, N.halfPlaneCover w = M.halfPlaneCover w) :
    ∃ r : OriginalClosedGeodesic N,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range r.curve = range q.curve ∧ r.length = q.length := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  have hcover' (w : ℍ) : N.halfPlaneCover w = M.halfPlaneCover ((1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)⁻¹ • w) := by
    simpa only [inv_one, one_smul] using hcover w
  obtain ⟨r, hr, _hcovr, htrace, hlen⟩ := q.exists_SL_coordinate_period hq N 1 hcover' A
    ((hΓ A).mp hAΓ) hA ht hcov
  exact ⟨r, hr, htrace, hlen⟩

/-- Equal ordered intrinsic full cuff lengths determine arbitrary original
hyperbolic pants. The result includes an actual analytic homeomorphism of
both original whole extensions preserving the original kernels and every
specified boundary label. The single-pants normalization is now proved. -/
theorem originalPants_equivalence_of_intrinsic_cuff_lengths_proved
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (P : Set X) (U : Set Y)
    (hP : IsHyperbolicPairOfPants M P) (hU : IsHyperbolicPairOfPants N U)
    (z : M.discCover ⁻¹' P) (w : N.discCover ⁻¹' U)
    (L : Fin 3 → Set (PantsNielsenExtension M P z))
    (K : Fin 3 → Set (PantsNielsenExtension N U w))
    (hLinj : Function.Injective L) (hKinj : Function.Injective K)
    (hLall : range L = {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
      connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T})
    (hKall : range K = {T | ∃ x ∈ frontier (pantsNielsenKernel N U w),
      connectedComponentIn (frontier (pantsNielsenKernel N U w)) x = T})
    (hperiods :
      ∃ (b : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
        (c : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel N U w)),
        (∀ i, Function.Injective ((b i).periodic.lift :
          AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧ range (b i).curve = L i) ∧
        (∀ i, Function.Injective ((c i).periodic.lift :
          AddCircle (1 : ℝ) → PantsNielsenExtension N U w) ∧ range (c i).curve = K i) ∧
        ∀ i, (b i).length = (c i).length) :
    RiemannConformallyEquivalent (pantsOriginalRiemannSurface M P hP)
      (pantsOriginalRiemannSurface N U hU) ∧
    ∃ f : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N U w,
      RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
        (pantsNielsenExtensionRiemannSurface N U w).toRiemannAtlas f ∧
      f '' pantsNielsenKernel M P z = pantsNielsenKernel N U w ∧
      ∀ i, f '' L i = K i := by
  classical
  obtain ⟨b, c, hb, hc, hlen⟩ := hperiods
  let hNP := ownPantsKernelNormalizationUnoriented_proved M P hP z
  let hNU := ownPantsKernelNormalizationUnoriented_proved N U hU w
  let BP := Classical.choose hNP
  let BU := Classical.choose hNU
  obtain ⟨_hgroupP, hpP, _hcuffsP, _hnormalizeP⟩ := Classical.choose_spec hNP
  obtain ⟨_hgroupU, hpU, _hcuffsU, _hnormalizeU⟩ := Classical.choose_spec hNU
  have hchooseP (i : Fin 3) : ∃ r : OriginalClosedGeodesic BP,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
      range r.curve = range (b i).curve ∧ r.length = (b i).length := by
    apply (b i).exists_same_cover_model (hb i).1 BP
    intro u
    exact (hpP u).trans (pantsNielsenExtensionModel_halfPlaneCover M P z u).symm
  have hchooseU (i : Fin 3) : ∃ r : OriginalClosedGeodesic BU,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension N U w) ∧
      range r.curve = range (c i).curve ∧ r.length = (c i).length := by
    apply (c i).exists_same_cover_model (hc i).1 BU
    intro u
    exact (hpU u).trans (pantsNielsenExtensionModel_halfPlaneCover N U w u).symm
  choose b' hb' using hchooseP
  choose c' hc' using hchooseU
  apply originalPants_equivalence_of_intrinsic_cuff_lengths M N P U hP hU z w
    hNP hNU L K hLinj hKinj hLall hKall
  exact ⟨b', c', fun i => ⟨(hb' i).1, (hb' i).2.1.trans (hb i).2⟩,
    fun i => ⟨(hc' i).1, (hc' i).2.1.trans (hc i).2⟩,
    fun i => (hb' i).2.2.trans ((hlen i).trans (hc' i).2.2.symm)⟩

end LowDimensionalTopology.Geometry.Surfaces
