module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.Developing.AnalyticFrames
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AnalyticOrientation
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalIsometryClassification
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity

/-! The existing actual metric-chart germ construction, parameterized by the
same local geometric data for both original doubles and boundaryless surfaces.
This is the shared developing proof body; no global extension is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
variable {S : Type} [TopologicalSpace S] (D : CompleteHalfPlaneAtlas S)
/-- The actual metric charts make their genuine transition locally isometric,
without postulating a transition-isometry certificate. -/
theorem CompleteHalfPlaneAtlas.transition_locally_isometric
    (i j : D.index) (a : ℍ)
    (ha : a ∈ (D.transition i j).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball a r, ∀ w ∈ Metric.ball a r,
      dist (D.transition i j z)
        (D.transition i j w) = dist z w := by
  let := D.metric.replaceTopology D.topology_eq
  let E := D.halfChart i
  let F := D.halfChart j
  let x := E.symm a
  change a ∈ E.target ∧ x ∈ F.source at ha
  have hxE : x ∈ E.source := E.map_target ha.1
  obtain ⟨rE, hrE, hE⟩ := D.halfChart_locally_isometric i x hxE
  obtain ⟨rF, hrF, hF⟩ := D.halfChart_locally_isometric j x ha.2
  have hn : {z : ℍ | z ∈ E.target ∧ E.symm z ∈ Metric.ball x rE ∩ Metric.ball x rF} ∈ 𝓝 a := by
    exact Filter.inter_mem (E.open_target.mem_nhds ha.1)
      ((E.continuousAt_symm ha.1).preimage_mem_nhds
        ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self hrE, Metric.mem_ball_self hrF⟩))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr, ?_⟩
  intro z hz w hw
  have hzV := hball hz
  have hwV := hball hw
  calc
    dist (D.transition i j z)
        (D.transition i j w) =
      dist (F (E.symm z)) (F (E.symm w)) := rfl
    _ = dist (E.symm z) (E.symm w) := hF _ hzV.2.2 _ hwV.2.2
    _ = dist (E (E.symm z)) (E (E.symm w)) := (hE _ hzV.2.1 _ hwV.2.1).symm
    _ = dist z w := by rw [E.right_inv hzV.1, E.right_inv hwV.1]

/-- Every genuine transition germ extends to exactly one actual global analytic
hyperbolic isometry. Uniqueness concerns the map, not its matrix representative. -/
theorem CompleteHalfPlaneAtlas.transition_existsUnique_isometry_germ
    (i j : D.index) (a : ℍ)
    (ha : a ∈ (D.transition i j).source) :
    ∃! g : halfPlaneAnalyticIsometryGroup,
      (g.val : ℍ → ℍ) =ᶠ[𝓝 a] (D.transition i j) := by
  obtain ⟨r, hr, hd⟩ := D.transition_locally_isometric i j a ha
  obtain ⟨g, hg⟩ := Hyperbolic.exists_realGL_eqOn_of_dist_eq_on_open Metric.isOpen_ball
    ⟨a, Metric.mem_ball_self hr⟩ (D.transition i j) hd
  have heq : (fun z : ℍ => g • z) =ᶠ[𝓝 a] (D.transition i j) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds a hr) hg
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => g • z) a :=
    (D.transition_contMDiffAt i j a ha).mdifferentiableAt (by simp)
      |>.congr_of_eventuallyEq heq
  have hdet := Hyperbolic.realGL_det_pos_of_mdifferentiableAt_smul g a hmd
  let G := positiveRealGLAnalyticIsometry g hdet
  have hG : (G.val : ℍ → ℍ) =ᶠ[𝓝 a] (D.transition i j) := heq
  refine ⟨G, hG, ?_⟩
  intro K hK
  have hfun := K.property.2.eq_of_eventuallyEq G.property.2 (hK.trans hG.symm)
  exact Subtype.ext (Homeomorph.ext (congrFun hfun))

def CompleteHalfPlaneAtlas.transitionIsometryGerm
    (i j : D.index)
    (a : (D.transition i j).source) : halfPlaneAnalyticIsometryGroup :=
  (D.transition_existsUnique_isometry_germ i j a.val a.property).exists.choose

theorem CompleteHalfPlaneAtlas.transitionIsometryGerm_spec
    (i j : D.index)
    (a : (D.transition i j).source) :
    ((D.transitionIsometryGerm i j a).val : ℍ → ℍ) =ᶠ[𝓝 a.val]
      (D.transition i j) :=
  (D.transition_existsUnique_isometry_germ i j a.val a.property).exists.choose_spec

theorem CompleteHalfPlaneAtlas.transitionIsometryGerm_isLocallyConstant
    (i j : D.index) :
    IsLocallyConstant (D.transitionIsometryGerm i j) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  let G := D.transitionIsometryGerm i j a
  have hGa := D.transitionIsometryGerm_spec i j a
  have hopen : IsOpen {b : ℍ | (G.val : ℍ → ℍ) =ᶠ[𝓝 b]
      (D.transition i j)} := isOpen_setOfPred_eventually_nhds
  have hnear := continuous_subtype_val.continuousAt.eventually (hopen.mem_nhds hGa)
  filter_upwards [hnear] with b hb
  exact (D.transition_existsUnique_isometry_germ i j b.val b.property).unique
    (D.transitionIsometryGerm_spec i j b) hb



def CompleteHalfPlaneAtlas.chartOverlap (i j : D.index) :
    TopologicalSpace.Opens (S) :=
  ⟨(D.halfChart i).source ∩ (D.halfChart j).source,
    (D.halfChart i).open_source.inter (D.halfChart j).open_source⟩

def CompleteHalfPlaneAtlas.overlapCoordinate (i j : D.index)
    (x : D.chartOverlap i j) :
    (D.transition i j).source := by
  let E := D.halfChart i
  let F := D.halfChart j
  refine ⟨E x.val, ?_⟩
  change E x.val ∈ E.target ∧ E.symm (E x.val) ∈ F.source
  exact ⟨E.map_source x.property.1, by rw [E.left_inv x.property.1]; exact x.property.2⟩

theorem CompleteHalfPlaneAtlas.overlapCoordinate_continuous (i j : D.index) :
    Continuous (D.overlapCoordinate i j) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((D.halfChart i).continuousAt x.property.1).comp continuous_subtype_val.continuousAt

def CompleteHalfPlaneAtlas.changeIsometry (i j : D.index)
    (x : D.chartOverlap i j) : halfPlaneAnalyticIsometryGroup :=
  D.transitionIsometryGerm i
    j (D.overlapCoordinate i j x)

theorem CompleteHalfPlaneAtlas.changeIsometry_spec (i j : D.index)
    (x : D.chartOverlap i j) :
    ((D.changeIsometry i j x).val : ℍ → ℍ) =ᶠ[𝓝 (D.halfChart i x.val)]
      (D.transition i j) :=
  D.transitionIsometryGerm_spec i
    j (D.overlapCoordinate i j x)

theorem CompleteHalfPlaneAtlas.changeIsometry_isLocallyConstant (i j : D.index) :
    IsLocallyConstant (D.changeIsometry i j) :=
  (D.transitionIsometryGerm_isLocallyConstant i
    j).comp_continuous (D.overlapCoordinate_continuous i j)

theorem CompleteHalfPlaneAtlas.changeIsometry_apply (i j : D.index)
    (x : D.chartOverlap i j) :
    (D.changeIsometry i j x).val (D.halfChart i x.val) =
      D.halfChart j x.val := by
  have h := (D.changeIsometry_spec i j x).eq_of_nhds
  change (D.changeIsometry i j x).val (D.halfChart i x.val) =
    D.halfChart j ((D.halfChart i).symm (D.halfChart i x.val)) at h
  rwa [(D.halfChart i).left_inv x.property.1] at h

/-- The chosen genuine transition isometries satisfy the actual triple-overlap cocycle. -/
theorem CompleteHalfPlaneAtlas.changeIsometry_cocycle
    (i j k : D.index) (x : S)
    (hxi : x ∈ (D.halfChart i).source)
    (hxj : x ∈ (D.halfChart j).source)
    (hxk : x ∈ (D.halfChart k).source) :
    D.changeIsometry j k ⟨x, hxj, hxk⟩ * D.changeIsometry i j ⟨x, hxi, hxj⟩ =
      D.changeIsometry i k ⟨x, hxi, hxk⟩ := by
  let E := D.halfChart i
  let F := D.halfChart j
  let H := D.halfChart k
  let uij : D.chartOverlap i j := ⟨x, hxi, hxj⟩
  let ujk : D.chartOverlap j k := ⟨x, hxj, hxk⟩
  let uik : D.chartOverlap i k := ⟨x, hxi, hxk⟩
  let Gij := D.changeIsometry i j uij
  let Gjk := D.changeIsometry j k ujk
  let Gik := D.changeIsometry i k uik
  have hij := D.changeIsometry_spec i j uij
  have hjk := D.changeIsometry_spec j k ujk
  have hpoint : Gij.val (E x) = F x := D.changeIsometry_apply i j uij
  have hpull : (fun z : ℍ => Gjk.val (Gij.val z)) =ᶠ[𝓝 (E x)]
      (fun z : ℍ => D.transition j
        k (Gij.val z)) := by
    have ht : Tendsto Gij.val (𝓝 (E x)) (𝓝 (F x)) := by
      rw [← hpoint]
      exact Gij.val.continuous.continuousAt.tendsto
    exact ht.eventually hjk
  have hnear : ∀ᶠ z in 𝓝 (E x), E.symm z ∈ F.source := by
    have hmem : F.source ∈ 𝓝 (E.symm (E x)) := by rw [E.left_inv hxi]; exact F.open_source.mem_nhds hxj
    exact (E.continuousAt_symm (E.map_source hxi)).tendsto.eventually hmem
  have hprod : ((Gjk * Gij).val : ℍ → ℍ) =ᶠ[𝓝 (E x)]
      (D.transition i k) := by
    filter_upwards [hij, hpull, hnear] with z hz hijz hFz
    change Gjk.val (Gij.val z) = H (E.symm z)
    rw [hijz, hz]
    change H (F.symm (F (E.symm z))) = H (E.symm z)
    rw [F.left_inv hFz]
  exact (D.transition_existsUnique_isometry_germ i
    k (E x) (D.overlapCoordinate i k uik).property).unique
      hprod (D.changeIsometry_spec i k uik)

theorem CompleteHalfPlaneAtlas.changeIsometry_self
    (i : D.index) (x : S)
    (hx : x ∈ (D.halfChart i).source) : D.changeIsometry i i ⟨x, hx, hx⟩ = 1 := by
  let E := D.halfChart i
  let u : D.chartOverlap i i := ⟨x, hx, hx⟩
  have hid : ((1 : halfPlaneAnalyticIsometryGroup).val : ℍ → ℍ) =ᶠ[𝓝 (E x)]
      (D.transition i i) := by
    filter_upwards [E.open_target.mem_nhds (E.map_source hx)] with z hz
    exact (E.right_inv hz).symm
  exact (D.transition_existsUnique_isometry_germ i
    i (E x) (D.overlapCoordinate i i u).property).unique
      (D.changeIsometry_spec i i u) hid

end LowDimensionalTopology.Geometry.Surfaces
