module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.ModelCarriers
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.AnalyticCoverRefinement
public import LowDimensionalTopology.Geometry.Hyperbolic.Angle.AngleDomains

/-! # The countable lifted lines of a hyperbolic surface in Klein coordinates -/

@[expose] public section
noncomputable section

open Function Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope

open Hyperbolic Surfaces AnalyticZeroLines

def kleinPoint (z : ℍ) : Point := Complex.equivRealProdCLM (halfPlaneKleinCoordinate z)
abbrev kleinDisc : Set Point := range kleinPoint

theorem open_kleinDisc : IsOpen kleinDisc :=
  (Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp
    isOpenEmbedding_halfPlaneKleinCoordinate).isOpen_range

private theorem kleinPoint_injective : Injective kleinPoint :=
  Complex.equivRealProdCLM.injective.comp halfPlaneKleinCoordinate_injective

private theorem inv_kleinPoint (z : ℍ) : invFun kleinPoint (kleinPoint z) = z :=
  leftInverse_invFun kleinPoint_injective z

theorem affine_of_native (L : HalfPlaneLine) :
    ∃ l : AffineLine, ∀ z : ℍ, z ∈ L.carrier ↔ kleinPoint z ∈ line l := by
  obtain ⟨n, t, hn, hL⟩ := L.klein_affine_equation
  let φ : Column →ₗ[ℝ] ℝ := n.re • LinearMap.proj 0 + n.im • LinearMap.proj 1 - t • LinearMap.proj 2
  have hφ : φ ≠ 0 := by
    intro hz
    apply hn
    apply Complex.ext
    · simpa [φ] using LinearMap.congr_fun hz (![1, 0, 0] : Column)
    · simpa [φ] using LinearMap.congr_fun hz (![0, 1, 0] : Column)
  have eval (z : ℍ) : φ (lift (kleinPoint z)) = inner ℝ n (halfPlaneKleinCoordinate z) - t := by
    change n.re * (halfPlaneKleinCoordinate z).re + n.im * (halfPlaneKleinCoordinate z).im - t * 1 = _
    simp [Complex.inner, Complex.mul_re]; ring
  obtain ⟨γ, _, hγ⟩ := L.exists_isometric_param
  have h₀ : γ 0 ∈ L.carrier := hγ ▸ mem_range_self 0
  obtain ⟨l, hl⟩ := affine_kernel hφ (show φ (lift (kleinPoint (γ 0))) = 0 by
    rw [eval, sub_eq_zero]; exact (hL _).mp h₀)
  exact ⟨l, fun z => by rw [hL, hl, eval, sub_eq_zero]⟩

theorem native_of_affine {l : AffineLine} (h : (line l ∩ kleinDisc).Nonempty) :
    ∃ L : HalfPlaneLine, ∀ z : ℍ, z ∈ L.carrier ↔ kleinPoint z ∈ line l := by
  have hu := line_open_not_countable open_kleinDisc h
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.mp (fun hh => hu hh.countable)
  obtain ⟨z, rfl⟩ := hp.2
  obtain ⟨w, rfl⟩ := hq.2
  obtain ⟨L, hz, hw⟩ := exists_halfPlaneLine_through z w (fun he => hpq (congrArg kleinPoint he))
  obtain ⟨m, hm⟩ := affine_of_native L
  have he : l = m := by
    by_contra hne
    exact hpq (line_inter_subsingleton hne ⟨hp.1, (hm z).mp hz⟩ ⟨hq.1, (hm w).mp hw⟩)
  exact ⟨L, he.symm ▸ hm⟩

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
variable {RS : RiemannSurface S} {RT : RiemannSurface T}

def modelProjection (B : HyperbolicSurfaceModel RS) (p : Point) : S := B.halfPlaneCover (invFun kleinPoint p)

theorem modelProjection_kleinPoint (B : HyperbolicSurfaceModel RS) (z : ℍ) :
    modelProjection B (kleinPoint z) = B.halfPlaneCover z := by rw [modelProjection, inv_kleinPoint]

theorem modelCarrier_eq (B : HyperbolicSurfaceModel RS) {L : HalfPlaneLine} {l : AffineLine}
    (h : ∀ z : ℍ, z ∈ L.carrier ↔ kleinPoint z ∈ line l) :
    carrier kleinDisc (modelProjection B) l = projectedCarrier B.halfPlaneCover L := by
  ext x
  constructor
  · rintro ⟨p, ⟨hl, z, rfl⟩, rfl⟩
    exact ⟨z, (h z).mpr hl, (modelProjection_kleinPoint B z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨kleinPoint z, ⟨(h z).mp hz, mem_range_self z⟩, modelProjection_kleinPoint B z⟩

theorem modelDeckLifts (B : HyperbolicSurfaceModel RS) : DeckLifts kleinDisc (modelProjection B) := by
  classical
  let := B.halfPlaneDeckGroup_countable
  let move (g : B.halfPlaneDeckGroup) (p : Point) := kleinPoint (g • invFun kleinPoint p)
  have hm (g : B.halfPlaneDeckGroup) (z : ℍ) : move g (kleinPoint z) = kleinPoint (g • z) := by
    change kleinPoint (g • invFun kleinPoint (kleinPoint z)) = _
    rw [inv_kleinPoint]
  apply deckLifts_of_deck move
  · rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    rw [modelProjection_kleinPoint, modelProjection_kleinPoint, B.halfPlaneCover_eq_iff_exists_deck]
    exact exists_congr fun g => by rw [hm, kleinPoint_injective.eq_iff]
  · intro g l
    by_cases hn : (line l ∩ kleinDisc).Nonempty
    · obtain ⟨L, hL⟩ := native_of_affine hn
      obtain ⟨N, hN⟩ := Hyperbolic.Isometry.halfPlane_image_hLine (isometry_smul ℍ g.val) L
      obtain ⟨m, hm'⟩ := affine_of_native N
      refine ⟨m, ?_⟩
      ext p
      constructor
      · rintro ⟨_, ⟨hl, z, rfl⟩, rfl⟩
        rw [hm]
        have hgz : g • z ∈ N.carrier := hN ▸ mem_image_of_mem _ ((hL z).mpr hl)
        exact ⟨(hm' _).mp hgz, mem_range_self _⟩
      · rintro ⟨hp, w, rfl⟩
        have hw := (hm' w).mpr hp
        rw [← hN] at hw
        obtain ⟨z, hz, he⟩ := hw
        exact ⟨kleinPoint z, ⟨(hL z).mp hz, mem_range_self z⟩, (hm g z).trans (congrArg kleinPoint he)⟩
    · refine ⟨l, ?_⟩
      rw [not_nonempty_iff_eq_empty.mp hn, image_empty]

def modelSetting (B : HyperbolicSurfaceModel RS) (C : HyperbolicSurfaceModel RT) (f : S ≃ T)
    (U : Set Point) (ho : IsOpen U) (hu : U ⊆ kleinDisc) (hemb : InjOn (modelProjection B) U)
    (hfull : ∀ L : HalfPlaneLine, ∃ M : HalfPlaneLine,
      f '' projectedCarrier B.halfPlaneCover L = projectedCarrier C.halfPlaneCover M) : Setting S T where
  D := kleinDisc
  D' := kleinDisc
  U := U
  openD := open_kleinDisc
  openU := ho
  subD := hu
  π := modelProjection B
  π' := modelProjection C
  f := f
  embedded := hemb
  source := modelDeckLifts B
  target := modelDeckLifts C
  full := by
    intro l hl
    obtain ⟨L, hL⟩ := native_of_affine hl
    obtain ⟨M, hM⟩ := hfull L
    obtain ⟨m, hm⟩ := affine_of_native M
    exact ⟨m, by rw [modelCarrier_eq B hL, modelCarrier_eq C hm, hM]⟩

theorem model_projective_envelope {ι : Type*} [Countable ι] (B : HyperbolicSurfaceModel RS)
    (C : HyperbolicSurfaceModel RT) (f : S ≃ T) {U X : Set Point} (ho : IsOpen U) (hu : U ⊆ kleinDisc)
    (hemb : InjOn (modelProjection B) U)
    (hfull : ∀ L : HalfPlaneLine, ∃ M : HalfPlaneLine,
      f '' projectedCarrier B.halfPlaneCover L = projectedCarrier C.halfPlaneCover M)
    (r : ι → ProjectiveBranch) (hres : (Subtype.val : U → Point) ⁻¹' X ∈ residual U)
    (hcov : ∀ x ∈ U ∩ X, ∃ i, StraightRestrictions.coords.symm x ∈ (r i).domain ∧
      ∃ y ∈ kleinDisc, (r i).map (StraightRestrictions.coords.symm x) = affinePoint y ∧
        f (modelProjection B x) = modelProjection C y) :
    ∃ P : Set Matrix3, P.Countable ∧ ∀ a ∈ U, ∃ A ∈ P, ∃ y ∈ kleinDisc,
      ActsAt A a y ∧ f (modelProjection B a) = modelProjection C y :=
  (modelSetting B C f U ho hu hemb hfull).projective_envelope_from_analytic_cover r hres hcov

end LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope
