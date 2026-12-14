/-
Copyright (c) 2026 gpt-lean-low-dimensional-topology contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology contributors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePunctureFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.FiniteSimplexCells
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FunProp
/-!
# Half-space charts and finite CW type for the original retained deletion

The literal retained subtype inherits real half-space charts: logarithmic charts
straighten each actual retained coordinate circle, and exponential real-coordinate
charts cover the remaining interior. The atlas is only used at differentiability
zero. Removing all punctures gives a genuine compact retained kernel. The actual
radial deformation then transports its finite CW type to the same finite-point
complement and to the same original conformal presentation.
-/
@[expose] public section
noncomputable section
open Set Metric Topology
open scoped Manifold ContinuousMap
namespace LowDimensionalTopology.Geometry.Surfaces.RetainedHalfSpace

section SubtypeCharts
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the same local homeomorphism to its corresponding subspaces. -/
def subtypeChart (e : OpenPartialHomeomorph X Y) (s : Set X) (t : Set Y)
    (x : ↥s) (hx : x.val ∈ e.source)
    (h : ∀ z ∈ e.source, z ∈ s ↔ e z ∈ t) : OpenPartialHomeomorph ↥s ↥t := by
  classical
  exact {
    toFun z := if hz : z.val ∈ e.source then ⟨e z.val, (h z.val hz).mp z.property⟩
      else ⟨e x.val, (h x.val hx).mp x.property⟩
    invFun w := if hw : w.val ∈ e.target then
        ⟨e.symm w.val, (h _ (e.map_target hw)).mpr (by rw [e.right_inv hw]; exact w.property)⟩
      else x
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := by
      intro z hz
      change z.val ∈ e.source at hz
      rw [_root_.dite_eq_left hz]
      exact e.map_source hz
    map_target' := by
      intro w hw
      change w.val ∈ e.target at hw
      rw [_root_.dite_eq_left hw]
      exact e.map_target hw
    left_inv' := by
      intro z hz
      change z.val ∈ e.source at hz
      apply Subtype.ext
      rw [_root_.dite_eq_left hz, _root_.dite_eq_left (e.map_source hz)]
      exact e.left_inv hz
    right_inv' := by
      intro w hw
      change w.val ∈ e.target at hw
      apply Subtype.ext
      rw [_root_.dite_eq_left hw, _root_.dite_eq_left (e.map_target hw)]
      exact e.right_inv hw
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he := e.continuousOn
      rw [continuousOn_iff_continuous_domRestrict] at he
      have hc : Continuous (fun z : ↥(Subtype.val ⁻¹' e.source : Set ↥s) =>
          e z.val.val) :=
        he.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun z => z.property)
      convert hc.subtype_mk (fun z => (h z.val.val z.property).mp z.val.property) using 1
      funext z
      dsimp only [domRestrict]
      exact _root_.dite_eq_left z.property
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he := e.symm.continuousOn
      rw [continuousOn_iff_continuous_domRestrict] at he
      have hc : Continuous (fun w : ↥(Subtype.val ⁻¹' e.target : Set ↥t) =>
          e.symm w.val.val) :=
        he.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun w => w.property)
      convert hc.subtype_mk (fun w => (h _ (e.map_target w.property)).mpr
        (by rw [e.right_inv w.property]; exact w.val.property)) using 1
      funext w
      dsimp only [domRestrict]
      exact _root_.dite_eq_left w.property
  }

end SubtypeCharts
abbrev ClosedRightPlane := {z : ℂ // 0 ≤ z.re}

set_option backward.isDefEq.respectTransparency false in
/-- The literal closed right complex half-plane in the standard two-dimensional half-space model. -/
def rightPlaneHalfSpaceHomeomorph : ClosedRightPlane ≃ₜ EuclideanHalfSpace 2 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z.val, by
    rw [Complex.orthonormalBasisOneI_repr_apply]
    exact z.property⟩
  invFun w := ⟨Complex.orthonormalBasisOneI.repr.symm w.val, by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    simpa using w.property⟩
  left_inv z := by
    apply Subtype.ext
    exact Complex.orthonormalBasisOneI.repr.symm_apply_apply z.val
  right_inv w := by
    apply Subtype.ext
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply w.val
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk (fun z => by
      change 0 ≤ (Complex.orthonormalBasisOneI.repr z.val).ofLp 0
      rw [Complex.orthonormalBasisOneI_repr_apply]
      exact z.property)
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk (fun w => by
      change 0 ≤ (Complex.orthonormalBasisOneI.repr.symm w.val).re
      rw [Complex.orthonormalBasisOneI_repr_symm_apply]
      simpa using w.property)

set_option backward.isDefEq.respectTransparency false in
/-- A plane chart into the genuine open interior of the same closed half-plane. -/
def planePositiveChart : OpenPartialHomeomorph ℂ ClosedRightPlane where
  toFun z := ⟨⟨Real.exp z.re, z.im⟩, (Real.exp_pos z.re).le⟩
  invFun w := ⟨Real.log w.val.re, w.val.im⟩
  source := univ
  target := {w | 0 < w.val.re}
  map_source' z _ := Real.exp_pos z.re
  map_target' _ _ := mem_univ _
  left_inv' z _ := by apply Complex.ext <;> simp
  right_inv' w hw := by
    apply Subtype.ext
    apply Complex.ext
    · exact Real.exp_log hw
    · rfl
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  continuousOn_toFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    change Continuous (fun z : ℂ => Complex.equivRealProdCLM.symm (Real.exp z.re, z.im))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Real.continuous_exp.comp Complex.continuous_re).prodMk Complex.continuous_im)
  continuousOn_invFun := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    have hre : ContinuousAt (fun z : ClosedRightPlane => z.val.re) w :=
      (Complex.continuous_re.comp continuous_subtype_val).continuousAt
    have him : ContinuousAt (fun z : ClosedRightPlane => z.val.im) w :=
      (Complex.continuous_im.comp continuous_subtype_val).continuousAt
    have hlog : ContinuousAt (fun z : ClosedRightPlane => Real.log z.val.re) w :=
      ContinuousAt.comp (f := fun z : ClosedRightPlane => z.val.re) (x := w)
        (Real.continuousAt_log (ne_of_gt hw)) hre
    change ContinuousAt (fun z : ClosedRightPlane =>
      Complex.equivRealProdCLM.symm (Real.log z.val.re, z.val.im)) w
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hlog.prodMk him)

section Retained
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}

def carrierSet (D : FiniteRetainedBoundaryData R) : Set X :=
  {x | x ∉ (D.punctures : Set X) ∧ ∀ i, x ∉ (D.disks i).openDisk}

/-- The same coordinate neighborhood excluding all the other retained circles and punctures. -/
def boundaryNeighborhood (D : FiniteRetainedBoundaryData R) (i : Fin D.circleCount) :
    TopologicalSpace.Opens X := by
  let := R.t2Space
  refine ⟨(D.disks i).chart.target ∩
    ((D.punctures : Set X) ∪ ⋃ j : {j : Fin D.circleCount // j ≠ i},
      (D.disks j.val).closedDisk)ᶜ, ?_⟩
  exact (D.disks i).chart.open_target.inter
    ((D.punctures.finite_toSet.isClosed.union
      (isClosed_iUnion_of_finite fun (j : {j : Fin D.circleCount // j ≠ i}) =>
        (D.disks j.val).isClosed_closedDisk)).isOpen_compl)

theorem boundaryNeighborhood_mem (D : FiniteRetainedBoundaryData R) (i : Fin D.circleCount)
    (p : D.Carrier) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (he : (D.disks i).chart z = p.val) : p.val ∈ boundaryNeighborhood D i := by
  have hzi := (D.disks i).closedBall_subset_source (sphere_subset_closedBall hz)
  have hp : p.val ∈ (D.disks i).closedDisk := ⟨z, sphere_subset_closedBall hz, he⟩
  refine ⟨he ▸ (D.disks i).chart.map_source hzi, ?_⟩
  rintro (hP | hother)
  · exact p.property.1 hP
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hother
    have hdis : Disjoint (D.disks j.val).closedDisk (D.disks i).closedDisk := by
      simpa only [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using
        D.disjoint_closures j.property
    exact (disjoint_left.mp hdis) hj hp

theorem openDisk_iff_inverse_norm_lt (d : SmoothDiskNeighborhood R.toRiemannSurface)
    {x : X} (hx : x ∈ d.chart.target) :
    x ∈ d.openDisk ↔ ‖d.chart.symm x‖ < 1 := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hz' := d.closedBall_subset_source (ball_subset_closedBall hz)
    rw [← he, d.chart.left_inv hz']
    exact mem_ball_zero_iff.mp hz
  · intro hn
    exact ⟨d.chart.symm x, mem_ball_zero_iff.mpr hn, d.chart.right_inv hx⟩

theorem boundaryNeighborhood_carrier_iff (D : FiniteRetainedBoundaryData R)
    (i : Fin D.circleCount) {x : X} (hx : x ∈ boundaryNeighborhood D i) :
    x ∈ carrierSet D ↔ 1 ≤ ‖(D.disks i).chart.symm x‖ := by
  constructor
  · intro h
    exact not_lt.mp fun hn => h.2 i ((openDisk_iff_inverse_norm_lt _ hx.1).mpr hn)
  · intro hn
    refine ⟨fun hP => hx.2 (Or.inl hP), fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      exact (not_lt_of_ge hn) ((openDisk_iff_inverse_norm_lt _ hx.1).mp hj)
    · apply hx.2
      refine Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, ?_⟩)
      obtain ⟨z, hz, he⟩ := hj
      exact ⟨z, ball_subset_closedBall hz, he⟩

def unitRotation (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (starRingEnd ℂ ζ) (by
    apply star_ne_zero.mpr
    intro hz
    simp [hz] at hζ)

@[simp] theorem unitRotation_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : ℂ) :
    unitRotation ζ hζ z = starRingEnd ℂ ζ * z := rfl

theorem unitRotation_self (ζ : ℂ) (hζ : ‖ζ‖ = 1) : unitRotation ζ hζ ζ = 1 := by
  rw [unitRotation_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
  norm_num

def boundaryAmbientChart (D : FiniteRetainedBoundaryData R) (i : Fin D.circleCount)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : OpenPartialHomeomorph X ℂ :=
  (((D.disks i).chart.symm.restrOpen (boundaryNeighborhood D i)
      (boundaryNeighborhood D i).isOpen).trans
    (unitRotation ζ hζ).toOpenPartialHomeomorph).trans Complex.expOpenPartialHomeomorph.symm

@[simp] theorem boundaryAmbientChart_apply (D : FiniteRetainedBoundaryData R)
    (i : Fin D.circleCount) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x : X) :
    boundaryAmbientChart D i ζ hζ x =
      Complex.log (starRingEnd ℂ ζ * (D.disks i).chart.symm x) := rfl

theorem boundaryAmbientChart_source (D : FiniteRetainedBoundaryData R)
    (i : Fin D.circleCount) (ζ : ℂ) (hζ : ‖ζ‖ = 1) {x : X} :
    x ∈ (boundaryAmbientChart D i ζ hζ).source ↔
      x ∈ boundaryNeighborhood D i ∧
        starRingEnd ℂ ζ * (D.disks i).chart.symm x ∈ Complex.slitPlane := by
  change ((x ∈ (D.disks i).chart.target ∧ x ∈ boundaryNeighborhood D i) ∧ True) ∧ _ ↔ _
  constructor
  · intro h
    exact ⟨h.1.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨h.1.1, h.1⟩, trivial⟩, h.2⟩

theorem boundaryAmbientChart_carrier (D : FiniteRetainedBoundaryData R)
    (i : Fin D.circleCount) (ζ : ℂ) (hζ : ‖ζ‖ = 1) {x : X}
    (hx : x ∈ (boundaryAmbientChart D i ζ hζ).source) :
    x ∈ carrierSet D ↔ 0 ≤ (boundaryAmbientChart D i ζ hζ x).re := by
  obtain ⟨hW, hs⟩ := (boundaryAmbientChart_source D i ζ hζ).mp hx
  rw [boundaryNeighborhood_carrier_iff D i hW, boundaryAmbientChart_apply, Complex.log_re,
    Real.log_nonneg_iff (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hs))]
  simp only [norm_mul, Complex.norm_conj, hζ, one_mul]

theorem boundaryAmbientChart_contains (D : FiniteRetainedBoundaryData R)
    (i : Fin D.circleCount) (p : D.Carrier) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (he : (D.disks i).chart ζ = p.val) : p.val ∈ (boundaryAmbientChart D i ζ hζ).source := by
  rw [boundaryAmbientChart_source]
  have hball : ζ ∈ closedBall (0 : ℂ) 1 := by simpa using hζ.le
  have hinv : (D.disks i).chart.symm p.val = ζ := by
    rw [← he, (D.disks i).chart.left_inv ((D.disks i).closedBall_subset_source hball)]
  refine ⟨boundaryNeighborhood_mem D i p (by simpa using hζ) he, ?_⟩
  change unitRotation ζ hζ ((D.disks i).chart.symm p.val) ∈ Complex.slitPlane
  rw [hinv, unitRotation_self]
  exact Complex.one_mem_slitPlane

def boundaryHalfSpaceChart (D : FiniteRetainedBoundaryData R) (i : Fin D.circleCount)
    (p : D.Carrier) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (he : (D.disks i).chart ζ = p.val) :
    OpenPartialHomeomorph D.Carrier (EuclideanHalfSpace 2) :=
  (subtypeChart (boundaryAmbientChart D i ζ hζ) (carrierSet D) {z : ℂ | 0 ≤ z.re}
    p (boundaryAmbientChart_contains D i p hζ he)
    (fun _x hx => boundaryAmbientChart_carrier D i ζ hζ hx)).trans
      rightPlaneHalfSpaceHomeomorph.toOpenPartialHomeomorph

theorem boundaryHalfSpaceChart_contains (D : FiniteRetainedBoundaryData R)
    (i : Fin D.circleCount) (p : D.Carrier) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (he : (D.disks i).chart ζ = p.val) : p ∈ (boundaryHalfSpaceChart D i p ζ hζ he).source :=
  ⟨boundaryAmbientChart_contains D i p hζ he, mem_univ _⟩

def interiorAmbientChart (D : FiniteRetainedBoundaryData R) (x : X) :
    OpenPartialHomeomorph X ℂ := by
  let := R.toRiemannAtlas.toChartedSpace
  exact (chartAt ℂ x).restrOpen D.interiorOpen D.interiorOpen.isOpen

theorem interiorAmbientChart_contains (D : FiniteRetainedBoundaryData R) (x : X)
    (hx : x ∈ D.interiorOpen) : x ∈ (interiorAmbientChart D x).source := by
  let := R.toRiemannAtlas.toChartedSpace
  exact ⟨mem_chart_source ℂ x, hx⟩

theorem interiorAmbientChart_carrier (D : FiniteRetainedBoundaryData R) (x : X)
    {y : X} (hy : y ∈ (interiorAmbientChart D x).source) : y ∈ carrierSet D :=
  (D.interiorToCarrier ⟨y, hy.2⟩).property

def interiorHalfSpaceChart (D : FiniteRetainedBoundaryData R) (p : D.Carrier)
    (hp : p.val ∈ D.interiorOpen) : OpenPartialHomeomorph D.Carrier (EuclideanHalfSpace 2) :=
  (((subtypeChart (interiorAmbientChart D p.val) (carrierSet D) (univ : Set ℂ)
      p (interiorAmbientChart_contains D p.val hp)
      (fun _x hx => ⟨fun _ => mem_univ _, fun _ => interiorAmbientChart_carrier D p.val hx⟩)).trans
    (Homeomorph.Set.univ ℂ).toOpenPartialHomeomorph).trans planePositiveChart).trans
      rightPlaneHalfSpaceHomeomorph.toOpenPartialHomeomorph

theorem interiorHalfSpaceChart_contains (D : FiniteRetainedBoundaryData R)
    (p : D.Carrier) (hp : p.val ∈ D.interiorOpen) :
    p ∈ (interiorHalfSpaceChart D p hp).source :=
  ⟨⟨⟨interiorAmbientChart_contains D p.val hp, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩

/-- Every point of the literal retained carrier has a genuine half-space chart. -/
theorem exists_halfSpace_chart (D : FiniteRetainedBoundaryData R) (p : D.Carrier) :
    ∃ e : OpenPartialHomeomorph D.Carrier (EuclideanHalfSpace 2), p ∈ e.source := by
  classical
  by_cases hp : p.val ∈ D.interiorOpen
  · exact ⟨interiorHalfSpaceChart D p hp, interiorHalfSpaceChart_contains D p hp⟩
  · obtain ⟨i, ζ, hζ, he⟩ := (D.not_mem_interior_iff_boundary p).mp hp
    have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    exact ⟨boundaryHalfSpaceChart D i p ζ hnorm he,
      boundaryHalfSpaceChart_contains D i p ζ hnorm he⟩

/-- The actual retained deletion subtype, with its original topology and real half-space charts. -/
@[instance_reducible] def retainedChartedSpace (D : FiniteRetainedBoundaryData R) :
    ChartedSpace (EuclideanHalfSpace 2) D.Carrier where
  atlas := univ
  chartAt p := (exists_halfSpace_chart D p).choose
  mem_chart_source p := (exists_halfSpace_chart D p).choose_spec
  chart_mem_atlas _ := mem_univ _

/-- The real radial retraction preserves path connectedness from the same finite-point complement. -/
theorem retained_pathConnected (D : FiniteRetainedBoundaryData R) :
    PathConnectedSpace D.Carrier := by
  let := R.t2Space
  let : PathConnectedSpace ↥((D.centerPunctures : Set X)ᶜ) :=
    R.toRiemannSurface.finitePuncture_pathConnected D.centerPunctures
  let : PathConnectedSpace D.CenterPunctured :=
    D.centerPuncturedHomeomorph.symm.surjective.pathConnectedSpace
      D.centerPuncturedHomeomorph.symm.continuous
  have hrsurj : Function.Surjective D.radialRetraction :=
    fun z => ⟨D.centerPuncturedInclusion z, D.radialRetraction_inclusion z⟩
  exact hrsurj.pathConnectedSpace D.radialRetraction.continuous

/-- The compact retained kernel is an actual compact surface, and therefore has finite CW type. -/
theorem retained_finiteCWType (D : FiniteRetainedBoundaryData R) (hP : D.punctures = ∅) :
    TauCeti.FiniteCWType D.Carrier := by
  let := R.t2Space
  let := D.compactSpace_of_no_punctures hP
  let := retainedChartedSpace D
  let := retained_pathConnected D
  exact SimplexCW.compactSurface_finiteCWType D.Carrier

end Retained
end LowDimensionalTopology.Geometry.Surfaces.RetainedHalfSpace

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The original finite-point complement is homotopy equivalent to an actual compact retained kernel. -/
theorem ClosedRiemannSurface.exists_compactRetained_homotopyEquiv
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X) :
    ∃ D : FiniteRetainedBoundaryData R, D.punctures = ∅ ∧
      Nonempty (↥((P : Set X)ᶜ) ≃ₕ D.Carrier) := by
  obtain ⟨D, hD, hDP⟩ := R.exists_unpunctured_disk_data P
  let e₀ := D.homotopyEquivCenterPunctured.trans D.centerPuncturedHomeomorph.toHomotopyEquiv
  let e : D.Carrier ≃ₕ ↥((P : Set X)ᶜ) :=
    e₀.trans (Homeomorph.setCongr (congrArg (fun Q : Finset X => (Q : Set X)ᶜ) hDP)).toHomotopyEquiv
  exact ⟨D, hD, ⟨e.symm⟩⟩

/-- Finite actual punctures have finite CW type through their true compact smooth-disk truncation. -/
theorem ClosedRiemannSurface.finitePuncture_finiteCWType
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X) :
    TauCeti.FiniteCWType ↥((P : Set X)ᶜ) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := R.exists_compactRetained_homotopyEquiv P
  let := RetainedHalfSpace.retained_finiteCWType D hD
  exact e.finiteCWType

/-- The original presentation has a genuine compact retained kernel in its given closed surface. -/
theorem HasFiniteRetainedConformalPresentation.exists_compactRetained_homotopyEquiv
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (h : HasFiniteRetainedConformalPresentation U A) :
    ∃ X : Type, ∃ tX : TopologicalSpace X,
      letI := tX
      ∃ (R : ClosedRiemannSurface X) (D : FiniteRetainedBoundaryData R),
        D.punctures = ∅ ∧ Nonempty (S ≃ₕ D.Carrier) := by
  obtain ⟨X, tX, R, P, ⟨e⟩⟩ := h.exists_homotopyEquiv_finitePuncture
  let := tX
  obtain ⟨D, hD, ⟨eD⟩⟩ := R.exists_compactRetained_homotopyEquiv P
  exact ⟨X, tX, R, D, hD, ⟨e.trans eD⟩⟩

/-- The same original retained conformal finite-deletion presentation produces genuine finite CW type. -/
theorem HasFiniteRetainedConformalPresentation.finiteCWType
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (h : HasFiniteRetainedConformalPresentation U A) : TauCeti.FiniteCWType S := by
  obtain ⟨X, tX, R, D, hD, ⟨e⟩⟩ := h.exists_compactRetained_homotopyEquiv
  let := tX
  let := RetainedHalfSpace.retained_finiteCWType D hD
  exact e.finiteCWType

end LowDimensionalTopology.Geometry.Surfaces
