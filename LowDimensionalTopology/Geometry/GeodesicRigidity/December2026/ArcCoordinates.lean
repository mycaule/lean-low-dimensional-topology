module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.AdaptedArcCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.SingleProjectivity

/-! # Nondegeneracy of the source coordinates and collapse on a Klein patch -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces ArcReturn Assembly AnalyticZeroLines Envelope Collapse

/-- The arc contains two parameter values, so its coordinate map on the
underlying two-dimensional plane is an isomorphism. -/
theorem frame_read_kernel (E : Plane ≃L[ℝ] Plane) {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty)
    (u : I → ℍ) {L : HalfPlaneLine} (c : NativeLineChart L) (hu : ∀ t, u t ∈ L.carrier)
    (hc : ∀ t : I, ∃ k : ℝ, k ≠ 0 ∧ E (base (param t.1)) = k • pointColumn (u t))
    (x : Plane) (hx : c.ell x = 0) (hr : frameRead E x = 0) : x = 0 := by
  let B := (frameRead E).comp c.embed
  have hp (i : I) : ∃ v : Line, B v = param i.val := by
    let z := E (base (param i.val))
    obtain ⟨k, _, he⟩ := hc i
    have hz : c.ell z = 0 := by
      dsimp only [z]
      rw [he, map_smul, (c.carrier _).mp (hu i), smul_zero]
    refine ⟨c.read z, ?_⟩
    rw [show B (c.read z) = frameRead E (c.embed (c.read z)) from rfl, c.embed_read z hz]
    funext j
    change E.symm (E (base (param i.val))) j.castSucc = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    fin_cases j <;> rfl
  obtain ⟨s, hs⟩ := hn
  obtain ⟨t, ht, hne⟩ :=
    ((countable_singleton s).dense_compl ℝ).inter_open_nonempty I ho ⟨s, hs⟩
  have hts : t - s ≠ 0 := sub_ne_zero.mpr (show t ≠ s from hne)
  obtain ⟨v, hv⟩ := hp ⟨s, hs⟩
  obtain ⟨w, hw⟩ := hp ⟨t, ht⟩
  have hi : Injective B := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    let r := (y 0 - s * y 1) / (t - s)
    have he : r * (t - s) = y 0 - s * y 1 := div_mul_cancel₀ _ hts
    refine ⟨y 1 • v + r • (w - v), ?_⟩
    rw [map_add, map_smul, map_smul, map_sub, hw, hv]
    funext j
    fin_cases j
    · change y 1 * s + r * (t - s) = y 0
      rw [he]
      ring
    · change y 1 * 1 + r * (1 - 1) = y 1
      ring
  have h : B (c.read x) = 0 := by
    change frameRead E (c.embed (c.read x)) = 0
    rwa [c.embed_read _ hx]
  rw [← c.embed_read x hx, hi (h.trans (map_zero _).symm), map_zero]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem collapse_patch {ι : Type*} [Countable ι]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    {U : Set Point} (hU : IsOpen U) (hUd : U ⊆ kleinDisc) (hemb : InjOn (modelProjection S.model) U)
    (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M)
    (N M : ι → Column →ₗ[ℝ] Column) (hd : ∀ i, PencilDichotomy (N i) (M i))
    {C : Set HalfPlaneLine} (hc : C.Countable)
    (hcov : ∀ x ∈ U ∩ (lineUnion C)ᶜ, ∃ i, ∃ y ∈ kleinDisc,
      Proportional (N i (lift x) ⨯₃ M i (lift x)) (lift y) ∧
        f (modelProjection S.model x) = modelProjection T.model y) :
    ∃ A : Matrix3, ∀ z : ℍ, halfPlaneKleinCoordinate z ∈ Complex.equivRealProdCLM ⁻¹' U →
      ProjectiveCoverAgreementAt S T f A z := by
  let F := f ∘ modelProjection S.model
  have hf : InjOn F U := fun _ hx _ hy he => hemb hx hy (f.injective he)
  have hh (L : AffineLine) : ∃ M : HalfPlaneLine, ∀ x ∈ U ∩ line L,
      F x ∈ projectedCarrier T.model.halfPlaneCover M := by
    by_cases hn : (line L ∩ kleinDisc).Nonempty
    · obtain ⟨D, hD⟩ := native_of_affine hn
      obtain ⟨M, hM⟩ := hfull D
      refine ⟨M, fun x hx => ?_⟩
      rw [← hM, ← modelCarrier_eq S.model hD]
      exact ⟨modelProjection S.model x, ⟨x, ⟨hx.2, hUd hx.1⟩, rfl⟩, rfl⟩
    · exact ⟨.vertical 0, fun x hx => False.elim (hn ⟨x, hx.2, hUd hx.1⟩)⟩
  let K := localTargetMap T.model U hU F hf hh
  have hE := hc.image (fun L => (affine_of_native L).choose)
  obtain ⟨P, hP, h⟩ := disk_projective_cover K N M hd hE (fun x hx he =>
    hcov x ⟨hx, by rw [biUnion_image] at he; exact he⟩)
  obtain ⟨A, hall⟩ := single_projectivity K hP h
  refine ⟨A, fun z hz => ?_⟩
  obtain ⟨_, ⟨w, rfl⟩, ⟨t, ht, he⟩, hF⟩ := hall (kleinPoint z) hz
  have he' : A.val.mulVec (complexAffineLift (halfPlaneKleinCoordinate z)) =
      t • complexAffineLift (halfPlaneKleinCoordinate w) := he
  obtain ⟨hden, hw⟩ := projectiveAffineImage_eq_of_mulVec A.val ht he'
  refine ⟨hden.trans_ne ht, w, hw.symm, ?_⟩
  change f (modelProjection S.model (kleinPoint z)) = modelProjection T.model (kleinPoint w) at hF
  simpa only [modelProjection_kleinPoint] using hF.symm

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
