module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.GlobalExtension
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.RationalBranches

/-! # From a projectively covered arc to a global isometry (`prop:GA-projective-arc-cover-to-isometry`) -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly

open Hyperbolic Surfaces ArcReturn Envelope

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isometry_of_homogeneous_arc_coordinates {ι : Type*} (S : ClosedHyperbolicSurface X)
    (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M)
    {L M : HalfPlaneLine} (c : NativeLineChart L) (e : NativeLineChart M) (read : Plane →ₗ[ℝ] Line)
    (u w : ι → ℍ) (p : ι → ℝ)
    (hp : ∀ i, ∃ k : ℝ, k ≠ 0 ∧ read (pointColumn (u i)) = k • param (p i))
    (htrace : ∀ i, u i ∈ L.carrier ∧ w i ∈ M.carrier ∧
      T.model.halfPlaneCover (w i) = f (S.model.halfPlaneCover (u i)))
    {O : Set ℍ} (ho : IsOpen O) (hne : (L.carrier ∩ O).Nonempty) (hu : L.carrier ∩ O ⊆ range u)
    (hcover : CountableProjectiveBranches p (e.coord ∘ w)) :
    IsHomeomorph (f : X → Y) ∧ ∃ p : ℍ ≃ᵢ ℍ,
      (∀ z, T.model.halfPlaneCover (p z) = f (S.model.halfPlaneCover z)) ∧
      ∀ x y, T.model.distance (f x) (f y) = S.model.distance x y := by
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
  have hres : (Subtype.val : U → Point) ⁻¹' G ∈ residual U :=
    (tendsto_residual_of_isOpenMap (f := (Subtype.val : U → Point)) continuous_subtype_val
      hU.isOpenMap_subtype_val).eventually (show G ∈ residual Point from
        meagre_lineUnion (countable_commonLines S.model hab))
  obtain ⟨A,hA⟩ := T.model.halfPlaneCover_surjective (f (S.model.halfPlaneCover a))
  obtain ⟨B,hB⟩ := T.model.halfPlaneCover_surjective (f (S.model.halfPlaneCover b))
  obtain ⟨P,hP,hcov⟩ := hcover
  let : Countable P := hP.to_subtype
  let : Countable T.model.halfPlaneDeckGroup := T.model.halfPlaneDeckGroup_countable
  let J := (P × P) × T.model.halfPlaneDeckGroup × T.model.halfPlaneDeckGroup × T.model.halfPlaneDeckGroup
  let r (j : J) := branch A (j.2.2.1 • B)
    (endpointMap c e read a j.2.1.val j.1.1.val) (endpointMap c e read b j.2.2.2.val j.1.2.val)
  have hopen : halfPlaneKleinCoordinate '' O ⊆ ball 0 1 := by
    rw [← range_halfPlaneKleinCoordinate]
    exact image_subset_range _ _
  have hc (x : Point) (hx : x ∈ U ∩ G) : ∃ i : J, StraightRestrictions.coords.symm x ∈ (r i).domain ∧
      ∃ y ∈ kleinDisc, (r i).map (StraightRestrictions.coords.symm x) = Envelope.affinePoint y ∧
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
    have hr := branch_realized (x := StraightRestrictions.coords.symm (kleinPoint z))
      (C := endpointMap c e read a g.val Q) (D := endpointMap c e read b k.val V) hE hF hinter
    refine ⟨i,hr.1,kleinPoint y,mem_range_self y,hr.2,?_⟩
    simpa only [modelProjection_kleinPoint] using hy.symm
  obtain ⟨A',hlocal⟩ := Collapse.local_projectivity_of_analytic_cover S T f hU hUD hinj hfull r hres hc
  have hlocal' (z : ℍ) (hz : halfPlaneKleinCoordinate z ∈ D) : ProjectiveCoverAgreementAt S T f A' z :=
    hlocal z ((inU z).mpr hz)
  obtain ⟨hhome,p,_,hπ,hdist⟩ := isometry_lift_of_local_projective_agreement S T f f.bijective A'
    (show IsOpen D from Metric.isOpen_ball) ⟨_,mem_ball_self hd⟩ hinside hlocal' hfull
  exact ⟨hhome,p,hπ,hdist⟩

theorem projective_arc_cover_to_isometry {ι : Type*} (S : ClosedHyperbolicSurface X)
    (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M)
    {L M : HalfPlaneLine} (c : NativeLineChart L) (e : NativeLineChart M) (u w : ι → ℍ)
    (htrace : ∀ i, u i ∈ L.carrier ∧ w i ∈ M.carrier ∧
      T.model.halfPlaneCover (w i) = f (S.model.halfPlaneCover (u i)))
    {O : Set ℍ} (ho : IsOpen O) (hne : (L.carrier ∩ O).Nonempty) (hu : L.carrier ∩ O ⊆ range u)
    (hcover : CountableProjectiveBranches (c.coord ∘ u) (e.coord ∘ w)) :
    IsHomeomorph (f : X → Y) ∧ ∃ p : ℍ ≃ᵢ ℍ,
      (∀ z, T.model.halfPlaneCover (p z) = f (S.model.halfPlaneCover z)) ∧
      ∀ x y, T.model.distance (f x) (f y) = S.model.distance x y :=
  isometry_of_homogeneous_arc_coordinates S T f hfull c e c.read u w (c.coord ∘ u)
    (fun i => ⟨_,c.finite _ (htrace i).1,c.read_column _ (htrace i).1⟩) htrace ho hne hu hcover

end LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly
