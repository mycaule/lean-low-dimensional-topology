module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHubbardIntrinsicCompletion

/-!
# Original intrinsic lengths inside an actual ambient model

An isometry between the two actual region subspaces transports every
continuous path and its full metric variation. Consequently their intrinsic
length infima agree. The source need not be the whole ambient surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

private theorem regionPathVariationInf_image_le
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {P : Set X} {Q : Set Y} (E : P ≃ₜ Q)
    (hE : ∀ a b : P, edist (E a).val (E b).val = edist a.val b.val) (a b : P) :
    (⨅ γ : Path (E a).val (E b).val, ⨅ (_hγ : ∀ t : I, γ t ∈ Q), eVariationOn γ univ) ≤
      ⨅ γ : Path a.val b.val, ⨅ (_hγ : ∀ t : I, γ t ∈ P), eVariationOn γ univ := by
  apply le_iInf
  intro γ
  apply le_iInf
  intro hγ
  let c : C(I, P) := ⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩
  let δ : Path (E a).val (E b).val :=
    { toFun := fun t => (E (c t)).val
      continuous_toFun := continuous_subtype_val.comp (E.continuous.comp c.continuous)
      source' := congrArg (fun z : P => (E z).val) (Subtype.ext γ.source)
      target' := congrArg (fun z : P => (E z).val) (Subtype.ext γ.target) }
  have hδ (t : I) : δ t ∈ Q := (E (c t)).property
  have hvar : eVariationOn δ univ = eVariationOn γ univ :=
    eVariationOn_eq_of_pair_edist_eq δ γ univ (fun u _ v _ => hE (c u) (c v))
  exact (iInf_le_of_le δ (iInf_le _ hδ)).trans_eq hvar

/-- The full infimum of variations of paths inside a region is preserved by
an actual isometry of its original subspace, including infinite lengths. -/
theorem regionPathVariationInf_eq_of_isometry
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {P : Set X} {Q : Set Y} (E : P ≃ₜ Q)
    (hE : ∀ a b : P, edist (E a).val (E b).val = edist a.val b.val) (a b : P) :
    (⨅ γ : Path a.val b.val, ⨅ (_hγ : ∀ t : I, γ t ∈ P), eVariationOn γ univ) =
      ⨅ γ : Path (E a).val (E b).val, ⨅ (_hγ : ∀ t : I, γ t ∈ Q), eVariationOn γ univ := by
  apply le_antisymm
  · have hinv (x y : Q) : edist (E.symm x).val (E.symm y).val = edist x.val y.val := by
      simpa only [E.apply_symm_apply] using (hE (E.symm x) (E.symm y)).symm
    have h := regionPathVariationInf_image_le E.symm hinv (E a) (E b)
    rw [E.symm_apply_apply, E.symm_apply_apply] at h
    exact h
  · exact regionPathVariationInf_image_le E hE a b

end LowDimensionalTopology.Geometry.Auxiliary.Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller

/-- Original intrinsic lengths agree with the actual ambient Hubbard cut
when its region is isometric to the source region. Only those actual region
points are identified; no whole-surface metric match is assumed. -/
theorem originalRegionLengthInf_eq_hubbard_of_region_isometry
    {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    {R : RiemannSurface Y} (M : HyperbolicSurfaceModel R)
    {P : Set S} {Q : Set Y} (E : P ≃ₜ Q)
    (hmetric : ∀ a b : P, G.metric.dist a.val b.val = M.distance (E a).val (E b).val)
    (s : M.discCover ⁻¹' Q) (hQ : IsOpen Q) (hconn : IsPathConnected Q)
    (hconv : HConvex ((pantsNielsenExtensionModel M Q s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M Q s)) (a b : P) :
    originalRegionLengthInf G P a b = hubbardPieceLengthInf M Q (E a) (E b) := by
  let := G.metric.replaceTopology G.topology_eq
  let := M.metricSpace
  have he (x y : P) : edist (E x).val (E y).val = edist x.val y.val := by
    rw [edist_dist, edist_dist]
    exact congrArg ENNReal.ofReal (hmetric x y).symm
  exact (Auxiliary.Topology.regionPathVariationInf_eq_of_isometry E he a b).trans
    ((originalModel_pathLengthInf_eq_kernel_distance M Q s hQ hconn hconv (E a) (E b)).trans
      (openLiftKernel_hubbard_lengthInf_eq_distance M Q s hQ hconn hconv (E a) (E b)).symm)

end LowDimensionalTopology.Geometry.Surfaces
