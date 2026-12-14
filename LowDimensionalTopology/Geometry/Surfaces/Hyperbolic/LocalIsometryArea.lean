module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCoverAreaTransport
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalIsometryClassification

/-!
# Actual density area in native locally isometric surface coordinates

The existing injective disc-cover formula and the real Cayley change of
variables give the native half-plane area formula. An actual local isometry
chart agrees with a genuine GL isometry in a small native covering patch,
so preservation of the native density measure gives its local area formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Complex.UnitDisc Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

local instance : MeasurableSpace extendedUnitDisc := borel _
local instance : BorelSpace extendedUnitDisc := ⟨rfl⟩

/-- On an actual injective native covering patch, the original surface density
area is exactly the native upper-half-plane volume of every measurable subset. -/
theorem HyperbolicSurfaceModel.areaMeasure_halfPlaneCover_image_subset_of_injOn
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (V : Set ℍ) (hVo : IsOpen V) (hVc : IsConnected V)
    (hinj : InjOn M.halfPlaneCover V) (s : Set ℍ) (hs : MeasurableSet s) (hsV : s ⊆ V) :
    M.areaMeasure (M.halfPlaneCover '' s) = volume s := by
  let E := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hEV : IsOpen (E '' V) := E.isOpenMap V hVo
  have hEVc : IsConnected (E '' V) := hVc.image E E.continuous.continuousOn
  have hEi : InjOn M.discCover (E '' V) := by
    rintro u ⟨z, hz, rfl⟩ w ⟨v, hv, rfl⟩ he
    exact congrArg E (hinj hz hv he)
  have hEs : MeasurableSet (E '' s) := E.measurableEmbedding.measurableSet_image.mpr hs
  have hEsV : E '' s ⊆ E '' V := image_mono hsV
  have h := M.areaMeasure_discCover_image_subset_of_injOn (E '' V) hEV hEVc hEi
    (E '' s) hEs hEsV
  have hpoint : M.discCover '' (E '' s) = M.halfPlaneCover '' s := by rw [image_image]; rfl
  rw [hpoint] at h
  let F : extendedUnitDisc ≃ₜ 𝔻 := discFiniteHomeomorph
  have hfs : MeasurableSet (F '' (E '' s)) :=
    F.measurableEmbedding.measurableSet_image.mpr hEs
  have hcoord : discToHalfPlane '' (discFiniteHomeomorph '' (E '' s)) = s := by
    erw [image_image, image_image]
    have hf : (fun z : ℍ => discToHalfPlane (discFiniteHomeomorph (E z))) = id := by
      funext z
      change discToHalfPlane (discFiniteHomeomorph (discFiniteHomeomorph.symm (cayleyHomeomorph z))) = z
      erw [discFiniteHomeomorph.apply_symm_apply]
      exact discToHalfPlane_halfPlaneToDisc z
    rw [hf, image_id]
  exact h.trans ((discHyperbolicArea_eq_halfPlane_volume _ hfs).trans (congrArg volume hcoord))

/-- A genuine locally distance-preserving half-plane chart has the actual
native density-area formula on a neighbourhood of the given point. -/
theorem HyperbolicSurfaceModel.exists_area_chart_neighborhood
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (e : OpenPartialHomeomorph X ℍ) (y : X) (hye : y ∈ e.source)
    (hloc : ∃ D ∈ 𝓝 y, ∀ u ∈ D, ∀ v ∈ D, M.distance u v = dist (e u) (e v)) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ W ⊆ e.source ∧
      ∀ A : Set X, MeasurableSet A → A ⊆ W → M.areaMeasure A = volume (e '' A) := by
  obtain ⟨D, hDy, hdist⟩ := hloc
  obtain ⟨D₀, hD₀D, hD₀o, hyD₀⟩ := mem_nhds_iff.mp hDy
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective y
  obtain ⟨r, hr, hpdist⟩ := M.exists_halfPlaneCover_isometryOn_ball z
  obtain ⟨c, hzc, hc⟩ := M.halfPlaneCover_covering.isLocalHomeomorph z
  let V := connectedComponentIn
    ((Metric.ball z r ∩ c.source) ∩ M.halfPlaneCover ⁻¹' (D₀ ∩ e.source)) z
  have hVo : IsOpen V := ((Metric.isOpen_ball.inter c.open_source).inter
    ((hD₀o.inter e.open_source).preimage M.halfPlaneCover_covering.continuous)).connectedComponentIn
  have hzV : z ∈ V := mem_connectedComponentIn
    ⟨⟨Metric.mem_ball_self hr, hzc⟩, show M.halfPlaneCover z ∈ D₀ ∩ e.source from hz.symm ▸ ⟨hyD₀, hye⟩⟩
  have hVc : IsConnected V := ⟨⟨z, hzV⟩, isPreconnected_connectedComponentIn⟩
  have hVsub : V ⊆ (Metric.ball z r ∩ c.source) ∩ M.halfPlaneCover ⁻¹' (D₀ ∩ e.source) :=
    connectedComponentIn_subset _ _
  have hVi : InjOn M.halfPlaneCover V := by
    intro u hu v hv huv
    apply c.injOn (hVsub hu).1.2 (hVsub hv).1.2
    rw [← hc]
    exact huv
  obtain ⟨g, hg⟩ := Hyperbolic.exists_realGL_eqOn_of_dist_eq_on_open hVo ⟨z, hzV⟩
    (fun u => e (M.halfPlaneCover u)) (by
      intro u hu v hv
      exact (hdist _ (hD₀D (hVsub hu).2.1) _ (hD₀D (hVsub hv).2.1)).symm.trans
        (hpdist _ (hVsub hu).1.1 _ (hVsub hv).1.1))
  let W := M.halfPlaneCover '' V
  have hWo : IsOpen W := M.halfPlaneCover_covering.isLocalHomeomorph.isOpenMap V hVo
  refine ⟨W, hWo, ⟨z, hzV, hz⟩, ?_, ?_⟩
  · rintro w ⟨u, hu, rfl⟩
    exact (hVsub hu).2.2
  · intro A hA hAW
    let T := V ∩ M.halfPlaneCover ⁻¹' A
    have hT : MeasurableSet T := hVo.measurableSet.inter
      (hA.preimage M.halfPlaneCover_covering.continuous.measurable)
    have hpT : M.halfPlaneCover '' T = A := by
      apply subset_antisymm
      · rintro w ⟨u, hu, rfl⟩
        exact hu.2
      · intro w hw
        obtain ⟨u, hu, huw⟩ := hAW hw
        exact ⟨u, ⟨hu, show M.halfPlaneCover u ∈ A from huw.symm ▸ hw⟩, huw⟩
    have heT : e '' A = (fun u : ℍ => g • u) '' T := by
      rw [← hpT, image_image]
      apply image_congr
      intro u hu
      exact (hg u hu.1).symm
    have hvol : volume ((fun u : ℍ => g • u) '' T) = volume T := by
      change volume (g • T) = volume T
      exact measure_smul volume g T
    calc
      M.areaMeasure A = M.areaMeasure (M.halfPlaneCover '' T) := congrArg M.areaMeasure hpT.symm
      _ = volume T := M.areaMeasure_halfPlaneCover_image_subset_of_injOn V hVo hVc hVi T hT inter_subset_left
      _ = volume (e '' A) := hvol.symm.trans (congrArg volume heT.symm)

end LowDimensionalTopology.Geometry.Surfaces
