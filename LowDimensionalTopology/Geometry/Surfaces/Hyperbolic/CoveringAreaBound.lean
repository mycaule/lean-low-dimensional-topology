module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LocalIsometryArea
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HalfPlanes
public import LowDimensionalTopology.Geometry.Auxiliary.Measure.LocalMeasureComparison

/-!
# Original quotient-image area is bounded by native covering area

Genuine small isometric balls form a countable native open cover. Measurable
disjointification reduces every Borel source set to proved injective local
area patches. Subadditivity of quotient images and exact additivity of the
source pieces give the global inequality without assuming global injectivity.
Actual Cayley change of variables yields the literal open-disc version.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Complex.UnitDisc
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

set_option backward.isDefEq.respectTransparency false in
/-- The original quotient image has at most its actual native covering
area. A genuine countable disjointification uses only proved injective
local area patches, and permits arbitrary global covering multiplicity. -/
theorem HyperbolicSurfaceModel.areaMeasure_halfPlaneCover_image_le
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (S : Set ℍ) (hS : MeasurableSet S) :
    M.areaMeasure (M.halfPlaneCover '' S) ≤ volume S := by
  classical
  let := M.metricSpace
  choose r hr hd using M.exists_halfPlaneCover_isometryOn_ball
  let V : ℍ → Set ℍ := fun z => Metric.ball z (r z)
  have hVo (z : ℍ) : IsOpen (V z) := Metric.isOpen_ball
  have hzV (z : ℍ) : z ∈ V z := Metric.mem_ball_self (hr z)
  have hVc (z : ℍ) : IsConnected (V z) :=
    ⟨⟨z, hzV z⟩, (hConvex_metric_ball z (r z)).isPreconnected⟩
  have hVi (z : ℍ) : InjOn M.halfPlaneCover (V z) := by
    intro u hu v hv he
    apply dist_eq_zero.mp
    rw [← hd z u hu v hv, he]
    change dist (M.halfPlaneCover v) (M.halfPlaneCover v) = 0
    exact dist_self _
  have hcover : univ ⊆ ⋃ z : ℍ, V z := fun z _ => mem_iUnion.mpr ⟨z, hzV z⟩
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover V hVo hcover
  have hcov : ⋃ n, V (c n) = univ := eq_univ_of_univ_subset hc
  let D := disjointed (fun n => V (c n))
  have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (fun n => (hVo (c n)).measurableSet)
  have hDcov : ⋃ n, D n = univ := (iUnion_disjointed : (⋃ n, D n) = ⋃ n, V (c n)).trans hcov
  let Q : ℕ → Set ℍ := fun n => S ∩ D n
  have hQ : ∀ n, MeasurableSet (Q n) := fun n => hS.inter (hD n)
  have hQdis : Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
    intro i j hij
    exact ((disjoint_disjointed (fun n => V (c n))) hij).mono inter_subset_right inter_subset_right
  have hQcov : ⋃ n, Q n = S := by
    change (⋃ n, S ∩ D n) = S
    rw [← inter_iUnion, hDcov, inter_univ]
  calc
    M.areaMeasure (M.halfPlaneCover '' S) = M.areaMeasure (⋃ n, M.halfPlaneCover '' Q n) := by
      rw [← image_iUnion, hQcov]
    _ ≤ ∑' n, M.areaMeasure (M.halfPlaneCover '' Q n) := measure_iUnion_le _
    _ = ∑' n, volume (Q n) := by
      apply tsum_congr
      intro n
      exact M.areaMeasure_halfPlaneCover_image_subset_of_injOn (V (c n)) (hVo _) (hVc _) (hVi _)
        (Q n) (hQ n) (fun _ hx => disjointed_subset _ n hx.2)
    _ = volume (⋃ n, Q n) := (measure_iUnion hQdis hQ).symm
    _ = volume S := congrArg volume hQcov

section DiscArea
local instance : MeasurableSpace extendedUnitDisc := borel _
local instance : BorelSpace extendedUnitDisc := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The same area upper bound in the literal original open disc coordinate. -/
theorem HyperbolicSurfaceModel.areaMeasure_discCover_image_le
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (S : Set extendedUnitDisc) (hS : MeasurableSet S) :
    M.areaMeasure (M.discCover '' S) ≤ discHyperbolicArea (discFiniteHomeomorph '' S) := by
  let E := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let T := E ⁻¹' S
  have hT : MeasurableSet T := hS.preimage E.continuous.measurable
  have hET : E '' T = S := E.surjective.image_preimage S
  let F : extendedUnitDisc ≃ₜ 𝔻 := discFiniteHomeomorph
  have hFS : MeasurableSet (F '' S) := F.measurableEmbedding.measurableSet_image.mpr hS
  have hcoord : discToHalfPlane '' (F '' S) = T := by
    rw [← hET, image_image, image_image]
    have hf : (fun z : ℍ => discToHalfPlane (F (E z))) = id := by
      funext z
      change discToHalfPlane (discFiniteHomeomorph (discFiniteHomeomorph.symm (cayleyHomeomorph z))) = z
      erw [discFiniteHomeomorph.apply_symm_apply]
      exact discToHalfPlane_halfPlaneToDisc z
    rw [hf, image_id]
  have hvolume : discHyperbolicArea (F '' S) = volume T :=
    (discHyperbolicArea_eq_halfPlane_volume _ hFS).trans (congrArg volume hcoord)
  have hImage : M.halfPlaneCover '' T = M.discCover '' S := by
    rw [← hET, image_image]
    rfl
  calc
    M.areaMeasure (M.discCover '' S) = M.areaMeasure (M.halfPlaneCover '' T) :=
      congrArg M.areaMeasure hImage.symm
    _ ≤ volume T := M.areaMeasure_halfPlaneCover_image_le T hT
    _ = discHyperbolicArea (discFiniteHomeomorph '' S) := hvolume.symm

end DiscArea
end LowDimensionalTopology.Geometry.Surfaces
