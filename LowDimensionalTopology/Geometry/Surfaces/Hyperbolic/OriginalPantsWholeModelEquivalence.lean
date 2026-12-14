module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ConnectedPantsExtension
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLengthUniqueness
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics

/-! Compare an arbitrary original pants' own extension with an actual
whole surface whose core has connected full preimage. The comparison uses
only the actual simple cuff traces and their complete original BV lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

/-- A whole homeomorphism transports the complete frontier component census. -/
theorem frontier_component_census_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (P : Set X) :
    (fun S : Set X => e '' S) ''
        {S | ∃ x ∈ frontier P, connectedComponentIn (frontier P) x = S} =
      {T | ∃ y ∈ frontier (e '' P), connectedComponentIn (frontier (e '' P)) y = T} := by
  ext T
  constructor
  · rintro ⟨S, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨e x, ?_, ?_⟩
    · rw [← e.image_frontier]
      exact mem_image_of_mem e hx
    · dsimp only
      rw [e.image_connectedComponentIn hx, e.image_frontier]
  · rintro ⟨y, hy, rfl⟩
    rw [← e.image_frontier] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨connectedComponentIn (frontier P) x, ⟨x, hx, rfl⟩, ?_⟩
    dsimp only
    rw [e.image_connectedComponentIn hx, e.image_frontier]

/-- The same whole-cover square transports simplicity as well as the
literal original geodesic curve, its complete trace and full BV length. -/
theorem OriginalClosedGeodesic.exists_simple_homeomorphic_image
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (N : HyperbolicSurfaceModel S) (e : X ≃ₜ Y)
    (hcover : ∀ u : ℍ, N.halfPlaneCover u = e (M.halfPlaneCover u)) :
    ∃ r : OriginalClosedGeodesic N,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      (∀ t, r.curve t = e (q.curve t)) ∧
      range r.curve = e '' range q.curve ∧ r.length = q.length := by
  obtain ⟨r, hr, _hprefix, hlen⟩ :=
    M.exists_image_original_closed_geodesic N e (IsometryEquiv.refl ℍ) hcover q
  refine ⟨r, ?_, hr, ?_, hlen⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    apply hq
    change q.curve s = q.curve t
    apply e.injective
    rw [← hr s, ← hr t]
    exact hst
  · calc
      range r.curve = range ((e : X → Y) ∘ q.curve) := congrArg range (funext hr)
      _ = e '' range q.curve := range_comp e q.curve

/-- Equal actual full cuff lengths give an analytic comparison with the
whole target model, when the target's full core preimage is connected. -/
theorem originalPants_equivalence_to_whole_model_of_cuff_lengths
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (P : Set X) (U : Set Y)
    (hP : IsHyperbolicPairOfPants M P) (hU : IsHyperbolicPairOfPants N U)
    (z : M.discCover ⁻¹' P) (w : N.discCover ⁻¹' U)
    (hconn : IsPreconnected (N.discCover ⁻¹' U))
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (r : Fin 3 → OriginalClosedGeodesic N)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z))
    (hr : ∀ i, Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → Y))
    (hqinj : Function.Injective (fun i => range (q i).curve))
    (hrinj : Function.Injective (fun i => range (r i).curve))
    (hqall : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
        connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T})
    (hrall : range (fun i => range (r i).curve) =
      {T | ∃ x ∈ frontier U, connectedComponentIn (frontier U) x = T})
    (hlen : ∀ i, (q i).length = (r i).length) :
    ∃ f : PantsNielsenExtension M P z ≃ₜ Y,
      RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas S.toRiemannAtlas f ∧
      f '' pantsNielsenKernel M P z = U ∧ ∀ i, f '' range (q i).curve = range (r i).curve := by
  let e := pantsNielsenExtensionHomeomorph N U w hconn
  have heU : e '' pantsNielsenKernel N U w = U :=
    pantsNielsenExtensionHomeomorph_kernel_image N U w hconn hU
  have hei : e.symm '' U = pantsNielsenKernel N U w := by
    calc
      e.symm '' U = e.symm '' (e '' pantsNielsenKernel N U w) := congrArg (fun T => e.symm '' T) heU.symm
      _ = pantsNielsenKernel N U w := e.symm_image_image _
  have hcover (u : ℍ) : (pantsNielsenExtensionModel N U w).halfPlaneCover u = e.symm (N.halfPlaneCover u) := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  have hchoose (i : Fin 3) := (r i).exists_simple_homeomorphic_image (hr i)
    (pantsNielsenExtensionModel N U w) e.symm hcover
  choose c hc using hchoose
  have hcinj : Function.Injective (fun i => range (c i).curve) := by
    intro i j hij
    apply hrinj
    apply Set.image_injective.mpr e.symm.injective
    rw [← (hc i).2.2.1, ← (hc j).2.2.1]
    exact hij
  have hcall : range (fun i => range (c i).curve) =
      {T | ∃ x ∈ frontier (pantsNielsenKernel N U w),
        connectedComponentIn (frontier (pantsNielsenKernel N U w)) x = T} := by
    calc
      range (fun i => range (c i).curve) = range (fun i => e.symm '' range (r i).curve) :=
        congrArg range (funext fun i => (hc i).2.2.1)
      _ = (fun T : Set Y => e.symm '' T) '' range (fun i => range (r i).curve) :=
        range_comp (fun T : Set Y => e.symm '' T) (fun i => range (r i).curve)
      _ = _ := by rw [hrall, frontier_component_census_image, hei]
  obtain ⟨_hconformal, f, hf, hfk, hfl⟩ :=
    originalPants_equivalence_of_intrinsic_cuff_lengths_proved M N P U hP hU z w
      (fun i => range (q i).curve) (fun i => range (c i).curve)
      hqinj hcinj hqall hcall
      ⟨q, c, fun i => ⟨hq i, rfl⟩, fun i => ⟨(hc i).1, rfl⟩,
        fun i => (hlen i).trans (hc i).2.2.2.symm⟩
  refine ⟨f.trans e, (pantsNielsenExtensionHomeomorph_analytic N U w hconn).comp hf, ?_, ?_⟩
  · change (e ∘ f) '' pantsNielsenKernel M P z = U
    rw [image_comp, hfk, heU]
  · intro i
    change (e ∘ f) '' range (q i).curve = range (r i).curve
    rw [image_comp, hfl, (hc i).2.2.1]
    exact e.image_symm_image _

end LowDimensionalTopology.Geometry.Surfaces
