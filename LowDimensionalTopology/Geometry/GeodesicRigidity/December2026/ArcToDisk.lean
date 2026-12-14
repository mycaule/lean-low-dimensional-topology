module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.ArcCoordinates
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.NormalMap
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.TwoPencils

/-! # Realizing the two-pencil branches and obtaining one projectivity on a disk -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces ArcReturn Assembly AnalyticZeroLines Envelope Collapse

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem projectivity_on_disk {ι : Type*} (S : ClosedHyperbolicSurface X)
    (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M)
    {L M : HalfPlaneLine} (c : NativeLineChart L) (e : NativeLineChart M) (read : Plane →ₗ[ℝ] Line)
    (hr : ∀ v, c.ell v = 0 → read v = 0 → v = 0)
    (hM : f '' projectedCarrier S.model.halfPlaneCover L = projectedCarrier T.model.halfPlaneCover M)
    (u w : ι → ℍ) (p : ι → ℝ)
    (hp : ∀ i, ∃ k : ℝ, k ≠ 0 ∧ read (pointColumn (u i)) = k • param (p i))
    (htrace : ∀ i, u i ∈ L.carrier ∧ w i ∈ M.carrier ∧
      T.model.halfPlaneCover (w i) = f (S.model.halfPlaneCover (u i)))
    {O : Set ℍ} (ho : IsOpen O) (hne : (L.carrier ∩ O).Nonempty) (hu : L.carrier ∩ O ⊆ range u)
    (hcover : CountableProjectiveBranches p (e.coord ∘ w)) :
    ∃ (A : Matrix3) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ ball 0 1 ∧
      ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z := by
  classical
  obtain ⟨z₀,hzL,hzO⟩ := hne
  obtain ⟨a,b,ha,hb,hab⟩ := centers_off_carrier S.model L
  have off (x : ℍ) (h : S.model.halfPlaneCover x ∉ projectedCarrier S.model.halfPlaneCover L) :
      x ∉ L.carrier := fun hx => h (mem_image_of_mem _ hx)
  obtain ⟨d,hd,hinside,hemb,hproj⟩ := projection_disc S.model c (off a ha) (off b hb) hzL ho hzO
  let D := ball (halfPlaneKleinCoordinate z₀) d
  let U := Complex.equivRealProdCLM.symm ⁻¹' D
  have hU : IsOpen U := Metric.isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous
  have inU (z : ℍ) : kleinPoint z ∈ U ↔ halfPlaneKleinCoordinate z ∈ D := by
    change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM _) ∈ D ↔ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hUD : U ⊆ kleinDisc := by
    intro x hx
    have hdisk := hinside hx
    rw [← range_halfPlaneKleinCoordinate] at hdisk
    obtain ⟨z,hz⟩ := hdisk
    exact ⟨z,(congrArg Complex.equivRealProdCLM hz).trans (Complex.equivRealProdCLM.apply_symm_apply x)⟩
  have hinj : InjOn (modelProjection S.model) U := by
    intro x hx y hy he
    obtain ⟨p,rfl⟩ := hUD hx
    obtain ⟨q,rfl⟩ := hUD hy
    simp only [modelProjection_kleinPoint] at he
    exact congrArg kleinPoint (hemb ((inU p).mp hx) ((inU q).mp hy) he)
  let G := (lineUnion (commonLines S.model a b))ᶜ
  obtain ⟨A,hA⟩ := T.model.halfPlaneCover_surjective (f (S.model.halfPlaneCover a))
  obtain ⟨B,hB⟩ := T.model.halfPlaneCover_surjective (f (S.model.halfPlaneCover b))
  obtain ⟨P,hP,hcov⟩ := hcover
  let : Countable P := hP.to_subtype
  let : Countable T.model.halfPlaneDeckGroup := T.model.halfPlaneDeckGroup_countable
  let J := (P × P) × T.model.halfPlaneDeckGroup × T.model.halfPlaneDeckGroup × T.model.halfPlaneDeckGroup
  let N (j : J) := joinMap A (endpointMap c e read a j.2.1.val j.1.1.val)
  let R (j : J) := joinMap (j.2.2.1 • B) (endpointMap c e read b j.2.2.2.val j.1.2.val)
  have away (v V : ℍ) (hv : S.model.halfPlaneCover v ∉ projectedCarrier S.model.halfPlaneCover L)
      (hV : T.model.halfPlaneCover V = f (S.model.halfPlaneCover v)) :
      T.model.halfPlaneCover V ∉ projectedCarrier T.model.halfPlaneCover M := by
    rw [hV, ← hM]
    exact fun he => hv ((f.injective.mem_set_image).mp he)
  have hpair (j : J) : PencilDichotomy (N j) (R j) := by
    let W := j.2.2.1 • B
    have hW : T.model.halfPlaneCover W = f (S.model.halfPlaneCover b) :=
      ((T.model.halfPlaneCover_eq_iff_exists_deck B W).mpr ⟨j.2.2.1, rfl⟩).symm.trans hB
    have hAW : A ≠ W := fun he => hab (f.injective (hA.symm.trans
      ((congrArg T.model.halfPlaneCover he).trans hW)))
    exact pencil_dichotomy (N j) (R j) (pointColumn a) (pointColumn b) (pointColumn A) (pointColumn W)
      (pointColumn_ne a) (pointColumn_ne b) (pointColumn_ne A) (pointColumn_ne W)
      (distinct_columns (fun he => hab (congrArg S.model.halfPlaneCover he))) (distinct_columns hAW)
      (joinMap_kernel c e read hr (off a ha) _ _ (moved_form_ne T.model e j.2.1 (away a A ha hA)))
      (joinMap_kernel c e read hr (off b hb) _ _ (moved_form_ne T.model e j.2.2.2 (away b W hb hW)))
      (joinMap_normal _ _) (joinMap_normal _ _)
  have hopen : halfPlaneKleinCoordinate '' O ⊆ ball 0 1 := by
    rw [← range_halfPlaneKleinCoordinate]
    exact image_subset_range _ _
  have hc (x : Point) (hx : x ∈ U ∩ G) : ∃ i : J, ∃ y ∈ kleinDisc,
      Proportional (N i (lift x) ⨯₃ R i (lift x)) (lift y) ∧
        f (modelProjection S.model x) = modelProjection T.model y := by
    obtain ⟨z,rfl⟩ := hUD hx.1
    obtain ⟨hza,hzb⟩ := hproj z ((inU z).mp hx.1)
    obtain ⟨hpa,C,haC,hzC,hpC⟩ := projection_on_connector c hza
    obtain ⟨hpb,D',hbD,hzD,hpD⟩ := projection_on_connector c hzb
    have hCD : projectedCarrier S.model.halfPlaneCover C ≠ projectedCarrier S.model.halfPlaneCover D' := by
      intro he
      exact hx.2 (mem_lineUnion (C := commonLines S.model a b)
        ⟨mem_image_of_mem _ haC, he.symm ▸ mem_image_of_mem _ hbD⟩ hzC)
    obtain ⟨s,hs⟩ := hu hpa
    obtain ⟨t,ht⟩ := hu hpb
    obtain ⟨Q,hQ,hq⟩ := hcov s
    obtain ⟨V,hV,hv⟩ := hcov t
    obtain ⟨g,j,k,y,hy,hinter⟩ := realized_connectors S.model T.model f hfull ha hb
      (htrace s).1 (htrace t).1 haC hzC (hs.symm ▸ hpC) hbD hzD (ht.symm ▸ hpD) hCD hA hB
      (htrace s).2.2 (htrace t).2.2
    have hE := endpointMap_at c e read a g.val hopen hza hs (hp s) (htrace s).2.1 hq
    have hF := endpointMap_at c e read b k.val hopen hzb ht (hp t) (htrace t).2.1 hv
    let i : J := ((⟨Q,hQ⟩,⟨V,hV⟩),g,j,k)
    refine ⟨i, kleinPoint y, mem_range_self y, ?_, ?_⟩
    · exact join_intersection (x := pointColumn z)
        (C := endpointMap c e read a g.val Q) (D := endpointMap c e read b k.val V) hE hF hinter
    · simpa only [modelProjection_kleinPoint] using hy.symm
  obtain ⟨P, hlocal⟩ := collapse_patch S T f hU hUD hinj hfull N R hpair
    (countable_commonLines S.model hab) hc
  exact ⟨P, D, isOpen_ball, ⟨_, mem_ball_self hd⟩, hinside, fun z hz => hlocal z ((inU z).mpr hz)⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
