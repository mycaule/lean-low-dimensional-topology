module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CompactRetractFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedRadialDeformation
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePuncturePathConnected
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-! # Finite generation for the same original finite deletion

A finite-point complement is not compact. Genuine disjoint small disks provide
a compact truncation, and the actual radial strong deformation supplies its
retraction. The compact-retract theorem then applies to the original spaces.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology
open scoped Manifold ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

namespace FiniteRetainedBoundaryData

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}

/-- With no punctures, the literal retained carrier is a compact closed subset
of the same original closed Riemann surface. -/
theorem compactSpace_of_no_punctures (D : FiniteRetainedBoundaryData R)
    (hP : D.punctures = ∅) : CompactSpace D.Carrier := by
  let := R.compactSpace
  have heq : {x : X | x ∉ (D.punctures : Set X) ∧ ∀ i, x ∉ (D.disks i).openDisk} =
      (⋃ i, (D.disks i).openDisk)ᶜ := by
    ext x
    simp [hP]
  change CompactSpace ↥{x : X | x ∉ (D.punctures : Set X) ∧ ∀ i, x ∉ (D.disks i).openDisk}
  apply isCompact_iff_compactSpace.mp
  rw [heq]
  exact (isOpen_iUnion (fun i => (D.disks i).isOpen_openDisk)).isClosed_compl.isCompact

set_option backward.isDefEq.respectTransparency false in
/-- The actual retained compact surface has finitely generated fundamental
group, using its genuine retraction from the same punctured closed surface. -/
theorem fundamentalGroup_fg_of_no_punctures (D : FiniteRetainedBoundaryData R)
    (hP : D.punctures = ∅) (x : D.Carrier) : Group.FG (FundamentalGroup D.Carrier x) := by
  let := R.t2Space
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace 𝓘(ℝ, ℂ) X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let V : TopologicalSpace.Opens X :=
    ⟨(D.centerPunctures : Set X)ᶜ, D.centerPunctures.finite_toSet.isClosed.isOpen_compl⟩
  let : StronglyLocallyContractibleSpace ℂ := GC.Topology.normed_stronglyLocallyContractible ℂ
  let : StronglyLocallyContractibleSpace V := GC.Topology.charted_stronglyLocallyContractible ℂ V
  let : PathConnectedSpace V := R.toRiemannSurface.finitePuncture_pathConnected D.centerPunctures
  let e : D.CenterPunctured ≃ₜ V := D.centerPuncturedHomeomorph
  let j : C(D.Carrier, V) := (⟨e, e.continuous⟩ : C(D.CenterPunctured, V)).comp D.centerPuncturedInclusion
  let r : C(V, D.Carrier) := D.radialRetraction.comp (⟨e.symm, e.symm.continuous⟩ : C(V, D.CenterPunctured))
  have hr (z : D.Carrier) : r (j z) = z := by
    change D.radialRetraction (e.symm (e (D.centerPuncturedInclusion z))) = z
    rw [e.symm_apply_apply, D.radialRetraction_inclusion]
  have hrsurj : Function.Surjective r := fun z => ⟨j z, hr z⟩
  let : CompactSpace D.Carrier := D.compactSpace_of_no_punctures hP
  let : PathConnectedSpace D.Carrier := hrsurj.pathConnectedSpace r.continuous
  exact Auxiliary.compact_retract_fundamentalGroup_fg j r hr x

end FiniteRetainedBoundaryData

set_option backward.isDefEq.respectTransparency false in
/-- Every finite actual subset of a closed Riemann surface is precisely the
center set of a genuine compact retained-disk truncation. -/
theorem ClosedRiemannSurface.exists_unpunctured_disk_data
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X) :
    ∃ D : FiniteRetainedBoundaryData R, D.punctures = ∅ ∧ D.centerPunctures = P := by
  classical
  obtain ⟨d, hd, hdisj⟩ := R.toRiemannSurface.exists_pairwise_disjoint_smoothDisks P
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let D : FiniteRetainedBoundaryData R :=
    { punctures := ∅
      circleCount := Fintype.card P
      disks := fun i => d (e i)
      disjoint_closures := by
        intro i j hij
        simpa only [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using
          hdisj (e.injective.ne hij)
      punctures_disjoint_closures := by intro i; simp }
  refine ⟨D, rfl, ?_⟩
  ext x
  change x ∈ (∅ : Finset X) ∪ Finset.univ.image (fun i => (d (e i)).center) ↔ x ∈ P
  simp only [Finset.empty_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hc : (d (e i)).center = (e i).val := hd (e i)
    exact hi ▸ (hc.symm ▸ (e i).property)
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    refine ⟨i, ?_⟩
    change (d (e i)).chart 0 = x
    rw [hd, hi]

set_option backward.isDefEq.respectTransparency false in
/-- The actual fundamental group of the same closed surface with finitely many
actual points removed is finitely generated, at every original base point. -/
theorem ClosedRiemannSurface.finitePuncture_fundamentalGroup_fg
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X)
    (x : ↥((P : Set X)ᶜ)) : Group.FG (FundamentalGroup ↥((P : Set X)ᶜ) x) := by
  obtain ⟨D, hD, hDP⟩ := R.exists_unpunctured_disk_data P
  let e₀ := D.homotopyEquivCenterPunctured.trans D.centerPuncturedHomeomorph.toHomotopyEquiv
  let e : D.Carrier ≃ₕ ↥((P : Set X)ᶜ) :=
    e₀.trans (Homeomorph.setCongr (congrArg (fun Q : Finset X => (Q : Set X)ᶜ) hDP)).toHomotopyEquiv
  let : Group.FG (FundamentalGroup D.Carrier (e.symm.toFun x)) :=
    D.fundamentalGroup_fg_of_no_punctures hD (e.symm.toFun x)
  let f := e.symm.fundamentalGroupMulEquiv x
  exact Group.fg_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective

set_option backward.isDefEq.respectTransparency false in
/-- A retained conformal finite-deletion presentation produces finite generation
of the actual fundamental group of the original surface. -/
theorem HasFiniteRetainedConformalPresentation.fundamentalGroup_fg
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (h : HasFiniteRetainedConformalPresentation U A) (s : S) :
    Group.FG (FundamentalGroup S s) := by
  obtain ⟨X, tX, R, P, ⟨e⟩⟩ := h.exists_homotopyEquiv_finitePuncture
  let := tX
  let : Group.FG (FundamentalGroup ↥((P : Set X)ᶜ) (e.toFun s)) :=
    R.finitePuncture_fundamentalGroup_fg P (e.toFun s)
  let f := e.fundamentalGroupMulEquiv s
  exact Group.fg_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective

end LowDimensionalTopology.Geometry.Surfaces
