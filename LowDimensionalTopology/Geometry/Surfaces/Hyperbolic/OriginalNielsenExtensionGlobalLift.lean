module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionAnalyticSeed
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenModelGeometry

/-!
# A global analytic lift of the original Nielsen interior comparison

The actual original region is saturated under its model's deck action. Its
convexity therefore makes the full lifted interior preconnected, so the
analytic real-linear fractional germ agrees with the retraction lift on
that entire interior. Analytic continuation then gives deck invariance on
the whole half-plane. Applying the same construction in the reverse direction
produces the exact equivalence of the two actual covering fibers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Topology Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Fuchsian Mobius

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {input : OriginalBorderedHyperbolicInput U A}
  {RY : RiemannSurface Y} {M : HyperbolicSurfaceModel RY}
  (D : OriginalNielsenExtension input M)

theorem OriginalNielsenExtension.preimage_interiorOpen_discCover :
    M.discCover ⁻¹' (D.interiorOpen : Set Y) = interior D.region := by
  let P := unitDiscMobiusInvariantDomain M.group M.invariant
  let : MulAction M.group extendedUnitDisc := mobiusDomainAction P
  let : ContinuousConstSMul M.group extendedUnitDisc := mobiusDomainContinuousConstSMul P
  have hR (g : M.group) :
      (Homeomorph.smul g : extendedUnitDisc ≃ₜ extendedUnitDisc) '' D.region = D.region := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact D.invariant g z hz
    · intro z hz
      exact ⟨g⁻¹ • z, D.invariant g⁻¹ z hz, smul_inv_smul g z⟩
  have hI (g : M.group) :
      (Homeomorph.smul g : extendedUnitDisc ≃ₜ extendedUnitDisc) '' interior D.region =
        interior D.region := by
    rw [Homeomorph.image_interior, hR g]
  rw [D.interiorOpen_eq]
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    have hq : mobiusDomainProjection P w = mobiusDomainProjection P z :=
      M.homeomorph.symm.injective he
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hq))
    have hwi : g⁻¹ • w ∈ interior D.region := by
      rw [← hI g⁻¹]
      exact ⟨w, hw, rfl⟩
    have hback : g⁻¹ • w = z := by
      apply Subtype.ext
      change g.val⁻¹ • w.val = z.val
      have hgv : g.val • z.val = w.val := congrArg Subtype.val hg
      rw [← hgv, inv_smul_smul]
    exact hback ▸ hwi
  · intro hz
    exact ⟨z, hz, rfl⟩

theorem OriginalNielsenExtension.liftedInterior_isPreconnected :
    IsPreconnected (M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y)) := by
  let C : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hcover : M.halfPlaneCover = M.discCover ∘ C := rfl
  have hV : M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y) = C ⁻¹' interior D.region := by
    rw [hcover, Set.preimage_comp, D.preimage_interiorOpen_discCover]
  let P := originalHyperbolicDiscGroup M
  let B := P.asFuchsianDisc
  have hq : cayleyMobius⁻¹.val '' B.carrier = openHalfPlaneSet := by
    change cayleyMobius.val.symm '' extendedUnitDisc = openHalfPlaneSet
    rw [← cayleyMobius_image_openHalfPlane]
    exact cayleyMobius.val.symm_image_image openHalfPlaneSet
  have hsub : (Subtype.val : extendedUnitDisc → ExtendedComplex) '' interior D.region ⊆
      B.carrier := by
    rintro _ ⟨z, _hz, rfl⟩
    exact z.property
  have hconv : HConvex (nielsenModelCoordinateSet cayleyMobius⁻¹
      ((Subtype.val : extendedUnitDisc → ExtendedComplex) '' interior D.region)) :=
    (B.hyperbolicallyConvex_iff_chart cayleyMobius⁻¹ hq _ hsub).mp D.convex
  have hC (z : ℍ) : (C z).val = cayleyMobius.val (extendedHalfPlanePoint z) := by
    have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc z)
    change _ = cayleyMobius.val (((z : ℂ) : ExtendedComplex))
    rw [cayleyMobius_apply, extendedCayley_halfPlane]
    exact he
  have hcoord : nielsenModelCoordinateSet cayleyMobius⁻¹
      ((Subtype.val : extendedUnitDisc → ExtendedComplex) '' interior D.region) =
      C ⁻¹' interior D.region := by
    ext z
    change extendedHalfPlanePoint z ∈ cayleyMobius⁻¹.val ''
      ((Subtype.val : extendedUnitDisc → ExtendedComplex) '' interior D.region) ↔
        C z ∈ interior D.region
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
      have hew : (C z).val = w.val := by
        rw [hC, ← he]
        exact cayleyMobius.val.apply_symm_apply w.val
      exact (Subtype.ext hew).symm ▸ hw
    · intro hz
      refine ⟨(C z).val, ⟨C z, hz, rfl⟩, ?_⟩
      change cayleyMobius.val.symm (C z).val = extendedHalfPlanePoint z
      rw [hC]
      exact cayleyMobius.val.symm_apply_apply _
  rw [hcoord] at hconv
  rw [hV]
  exact hconv.isPreconnected

variable {Z : Type} [TopologicalSpace Z] {RZ : RiemannSurface Z}
  {N : HyperbolicSurfaceModel RZ} (E : OriginalNielsenExtension input N)

theorem OriginalNielsenExtension.retractionMap_lift_eq_realGL_on_interior
    (F : C(ℍ, ℍ))
    (hF : ∀ z, N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z))
    (g : GL (Fin 2) ℝ) (hdet : 0 < g.det.val)
    (a : ℍ) (ha : M.halfPlaneCover a ∈ D.interiorOpen)
    (heq : (fun z : ℍ => g • z) =ᶠ[𝓝 a] F) :
    ∀ z, M.halfPlaneCover z ∈ D.interiorOpen → g • z = F z := by
  let V : TopologicalSpace.Opens ℍ :=
    ⟨M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y),
      D.interiorOpen.isOpen.preimage M.halfPlaneCover_covering.continuous⟩
  let : PreconnectedSpace V := Subtype.preconnectedSpace D.liftedInterior_isPreconnected
  have hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : V → ℍ) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω)).mdifferentiable (by simp)
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : V => F z.val) := by
    intro z
    exact (D.retractionMap_halfPlane_lift_mdifferentiableAt E F hF z.val z.property).comp z (hi z)
  have hFA := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hmd)
  have hgd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : V => g • z.val) :=
    (UpperHalfPlane.mdifferentiable_smul hdet).comp hi
  have hGA := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hgd)
  have heqV : (fun z : V => g • z.val) =ᶠ[𝓝 (⟨a, ha⟩ : V)] (fun z : V => F z.val) :=
    (continuous_subtype_val.continuousAt (x := (⟨a, ha⟩ : V))).tendsto.eventually heq
  have hfun := hGA.eq_of_eventuallyEq hFA heqV
  intro z hz
  exact congrFun hfun (⟨z, hz⟩ : V)

theorem OriginalNielsenExtension.exists_analytic_realGL_lift_on_interior :
    ∃ F : C(ℍ, ℍ),
      (∀ z, N.halfPlaneCover (F z) = D.retractionMap E (M.halfPlaneCover z)) ∧
      (∃ φ : deck M.halfPlaneCover →* deck N.halfPlaneCover,
        ∀ g z, F (g • z) = φ g • F z) ∧
      ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
        RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
          (fun z : ℍ => g • z) ∧
        ∀ z, M.halfPlaneCover z ∈ D.interiorOpen → g • z = F z := by
  obtain ⟨F, hF, hφ, g, hdet, hGA, a, r, hr, ha, hg⟩ :=
    D.exists_retractionMap_lift_analytic_realGL_germ E
  have heq : (fun z : ℍ => g • z) =ᶠ[𝓝 a] F :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds a hr) hg
  exact ⟨F, hF, hφ, g, hdet, hGA,
    D.retractionMap_lift_eq_realGL_on_interior E F hF g hdet a ha heq⟩



theorem OriginalNielsenExtension.retractionMap_mem_interior
    (y : Y) (hy : y ∈ D.interiorOpen) :
    D.retractionMap E y ∈ E.interiorOpen := by
  rw [D.retractionMap_interior E ⟨y, hy⟩]
  exact (D.interiorComparison E ⟨y, hy⟩).property

theorem OriginalNielsenExtension.retractionMap_inverse_on_interior
    (y : Y) (hy : y ∈ D.interiorOpen) :
    E.retractionMap D (D.retractionMap E y) = y := by
  rw [D.retractionMap_interior E ⟨y, hy⟩,
    E.retractionMap_interior D (D.interiorComparison E ⟨y, hy⟩)]
  simp [OriginalNielsenExtension.interiorComparison]

theorem OriginalNielsenExtension.realGL_preserves_cover_fibers
    (g : GL (Fin 2) ℝ)
    (hGA : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ)
      (RiemannAtlas.ofManifold ℍ) (fun z : ℍ => g • z))
    (hcore : ∀ z, M.halfPlaneCover z ∈ D.interiorOpen →
      N.halfPlaneCover (g • z) = D.retractionMap E (M.halfPlaneCover z)) :
    ∀ x y, M.halfPlaneCover x = M.halfPlaneCover y →
      N.halfPlaneCover (g • x) = N.halfPlaneCover (g • y) := by
  let := RZ.t2Space
  let : SimplyConnectedSpace ℍ := hyperbolicPlane_simplyConnectedSpace
  let : LocallyPathConnectedSpace ℍ := (RiemannAtlas.ofManifold ℍ).locallyPathConnectedSpace
  let V := M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y)
  have hV : IsOpen V := D.interiorOpen.isOpen.preimage M.halfPlaneCover_covering.continuous
  have hne : V.Nonempty := by
    obtain ⟨y, hy⟩ := D.interiorOpen_nonempty
    obtain ⟨a, rfl⟩ := M.halfPlaneCover_surjective y
    exact ⟨a, hy⟩
  have hdeck (γ : deck M.halfPlaneCover) :
      (fun z : ℍ => N.halfPlaneCover (g • (γ • z))) =
        (fun z : ℍ => N.halfPlaneCover (g • z)) := by
    have hγA := covering_deck_analytic_of_analytic M.halfPlaneCover_covering
      M.halfPlaneCover_analytic γ
    apply (N.halfPlaneCover_analytic.comp (hGA.comp hγA)).eq_of_eqOn_open
      (N.halfPlaneCover_analytic.comp hGA) hV hne
    intro z hz
    have hγz : M.halfPlaneCover (γ • z) ∈ D.interiorOpen := by
      rw [deck.proj_smul γ z]
      exact hz
    change N.halfPlaneCover (g • (γ • z)) = N.halfPlaneCover (g • z)
    rw [hcore (γ • z) hγz, hcore z hz, deck.proj_smul γ z]
  intro x y hxy
  obtain ⟨γ, hγ⟩ := covering_exists_deck_map M.halfPlaneCover_covering x y hxy
  rw [← hγ]
  exact (congrFun (hdeck γ) x).symm

theorem OriginalNielsenExtension.exists_analytic_realGL_cover_fiber_iff :
    ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
        (fun z : ℍ => g • z) ∧
      (∀ z, M.halfPlaneCover z ∈ D.interiorOpen →
        N.halfPlaneCover (g • z) = D.retractionMap E (M.halfPlaneCover z)) ∧
      ∀ x y, M.halfPlaneCover x = M.halfPlaneCover y ↔
        N.halfPlaneCover (g • x) = N.halfPlaneCover (g • y) := by
  let := RY.t2Space
  obtain ⟨F, hF, _hφ, g, hpos, hGA, hg⟩ := D.exists_analytic_realGL_lift_on_interior E
  have hgcore (z : ℍ) (hz : M.halfPlaneCover z ∈ D.interiorOpen) :
      N.halfPlaneCover (g • z) = D.retractionMap E (M.halfPlaneCover z) := by
    rw [hg z hz]
    exact hF z
  obtain ⟨H, hH, _hψ, h, _hposH, hHA, hh⟩ := E.exists_analytic_realGL_lift_on_interior D
  have hhcore (z : ℍ) (hz : N.halfPlaneCover z ∈ E.interiorOpen) :
      M.halfPlaneCover (h • z) = E.retractionMap D (N.halfPlaneCover z) := by
    rw [hh z hz]
    exact hH z
  have hinv : (fun z : ℍ => M.halfPlaneCover (h • (g • z))) = M.halfPlaneCover := by
    have hV : IsOpen (M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y)) :=
      D.interiorOpen.isOpen.preimage M.halfPlaneCover_covering.continuous
    have hne : (M.halfPlaneCover ⁻¹' (D.interiorOpen : Set Y)).Nonempty := by
      obtain ⟨y, hy⟩ := D.interiorOpen_nonempty
      obtain ⟨a, rfl⟩ := M.halfPlaneCover_surjective y
      exact ⟨a, hy⟩
    apply (M.halfPlaneCover_analytic.comp (hHA.comp hGA)).eq_of_eqOn_open
      M.halfPlaneCover_analytic hV hne
    intro z hz
    have hgz : N.halfPlaneCover (g • z) ∈ E.interiorOpen := by
      rw [hgcore z hz]
      exact D.retractionMap_mem_interior E _ hz
    change M.halfPlaneCover (h • (g • z)) = M.halfPlaneCover z
    rw [hhcore (g • z) hgz, hgcore z hz]
    exact D.retractionMap_inverse_on_interior E _ hz
  refine ⟨g, hpos, hGA, hgcore, ?_⟩
  intro x y
  constructor
  · exact D.realGL_preserves_cover_fibers E g hGA hgcore x y
  · intro hxy
    have hb := E.realGL_preserves_cover_fibers D h hHA hhcore (g • x) (g • y) hxy
    exact (congrFun hinv x).symm.trans (hb.trans (congrFun hinv y))



end LowDimensionalTopology.Geometry.Surfaces
