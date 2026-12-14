/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePunctureFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleFreeClasses

/-! Truncate actual puncture neighborhoods away from an entire specified
finite curve family. The compact retained kernel contains those same pointwise
circle maps, and its number of boundary circles is independent of the curves. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- The closed disks around the punctures can all avoid a prescribed compact set. -/
theorem RiemannSurface.exists_pairwise_disjoint_smoothDisks_avoiding_compact
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X) (P : Finset X)
    (K : Set X) (hK : IsCompact K) (hPK : Disjoint (P : Set X) K) :
    ∃ d : P → SmoothDiskNeighborhood R,
      (∀ p : P, (d p).chart 0 = p.val) ∧
      Pairwise (fun p q : P => Disjoint (d p).closedDisk (d q).closedDisk) ∧
      ∀ p : P, Disjoint (d p).closedDisk K := by
  let := R.t2Space
  obtain ⟨W, hW, hdis⟩ := P.finite_toSet.t2_separation
  have hex (p : P) := R.exists_smoothDiskNeighborhood_subset p.val (W p.val ∩ Kᶜ)
    (inter_mem ((hW p.val).2.mem_nhds (hW p.val).1)
      (hK.isClosed.isOpen_compl.mem_nhds (fun h => disjoint_left.mp hPK p.property h)))
  choose d hcenter hsub using hex
  refine ⟨d, hcenter, ?_, ?_⟩
  · intro p q hpq
    exact (hdis p.property q.property (fun he => hpq (Subtype.ext he))).mono
      (fun _ hx => (hsub p hx).1) (fun _ hx => (hsub q hx).1)
  · intro p
    exact disjoint_left.mpr (fun x hx h => (hsub p hx).2 h)

/-- A genuine compact truncation with exactly the original puncture census
and with every point of the prescribed compact set retained. -/
theorem ClosedRiemannSurface.exists_compact_disk_truncation_avoiding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X)
    (K : Set X) (hK : IsCompact K) (hPK : Disjoint (P : Set X) K) :
    ∃ D : FiniteRetainedBoundaryData R,
      D.punctures = ∅ ∧ D.centerPunctures = P ∧ D.circleCount = P.card ∧
      ∀ x ∈ K, ∀ i : Fin D.circleCount, x ∉ (D.disks i).openDisk := by
  classical
  obtain ⟨d, hd, hdis, havoid⟩ :=
    R.toRiemannSurface.exists_pairwise_disjoint_smoothDisks_avoiding_compact P K hK hPK
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let D : FiniteRetainedBoundaryData R :=
    { punctures := ∅
      circleCount := Fintype.card P
      disks := fun i => d (e i)
      disjoint_closures := by
        intro i j hij
        simpa only [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using
          hdis (e.injective.ne hij)
      punctures_disjoint_closures := by intro i; simp }
  refine ⟨D, rfl, ?_, by simp [D], ?_⟩
  · ext x
    change x ∈ (∅ : Finset X) ∪ Finset.univ.image (fun i => (d (e i)).center) ↔ x ∈ P
    simp only [Finset.empty_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have hc : (d (e i)).center = (e i).val := hd (e i)
      exact hi ▸ (hc.symm ▸ (e i).property)
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, by change (d (e i)).chart 0 = x; rw [hd, hi]⟩
  · intro x hx i hxi
    apply disjoint_left.mp (havoid (e i)) _ hx
    obtain ⟨z, hz, hzx⟩ := hxi
    exact ⟨z, Metric.ball_subset_closedBall hz, hzx⟩

/-- The literal inclusion of a retained truncation into its original punctured surface. -/
def FiniteRetainedBoundaryData.punctureInclusion
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (D : FiniteRetainedBoundaryData R) {P : Finset X} (hP : D.centerPunctures = P) :
    C(D.Carrier, ↥((P : Set X)ᶜ)) where
  toFun x := ⟨x.val, by
    classical
    intro hx
    have hp : x.val ∈ D.centerPunctures := hP.symm ▸ hx
    simp only [FiniteRetainedBoundaryData.centerPunctures, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with hp | ⟨i, hi⟩
    · exact x.property.1 hp
    · exact x.property.2 i (hi ▸ (D.disks i).center_mem_openDisk)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] theorem FiniteRetainedBoundaryData.punctureInclusion_val
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (D : FiniteRetainedBoundaryData R) {P : Finset X} (hP : D.centerPunctures = P) (x : D.Carrier) :
    (D.punctureInclusion hP x).val = x.val := rfl

/-- Every specified finite family lifts pointwise to one compact retained
kernel with precisely `P.card` boundary circles. No curve is moved. -/
theorem ClosedRiemannSurface.exists_compact_truncation_lifting_finite_circles
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (P : Finset X)
    {ι : Type} [Fintype ι] (c : ι → EssentialSimpleCircle ↥((P : Set X)ᶜ)) :
    ∃ (D : FiniteRetainedBoundaryData R) (hP : D.centerPunctures = P),
      D.punctures = ∅ ∧ D.circleCount = P.card ∧
      ∃ d : ι → EssentialSimpleCircle D.Carrier,
        ∀ i, (D.punctureInclusion hP).comp (d i).val = (c i).val := by
  classical
  let := R.t2Space
  let K : Set X := ⋃ i, range (fun z : Circle => ((c i).val z : X))
  have hK : IsCompact K := isCompact_iUnion (fun i =>
    isCompact_range (continuous_subtype_val.comp (c i).val.continuous))
  have hPK : Disjoint (P : Set X) K := by
    apply disjoint_left.mpr
    intro x hx hk
    obtain ⟨i, hi⟩ := mem_iUnion.mp hk
    obtain ⟨z, hzx⟩ := hi
    apply ((c i).val z).property
    change ((c i).val z : X) = x at hzx
    rwa [hzx]
  obtain ⟨D, hD, hP, hcard, havoid⟩ := R.exists_compact_disk_truncation_avoiding P K hK hPK
  let q (i : ι) : C(Circle, D.Carrier) :=
    ⟨fun z => ⟨((c i).val z : X), by simp [hD],
      fun j => havoid _ (mem_iUnion.mpr ⟨i, mem_range_self z⟩) j⟩,
      (continuous_subtype_val.comp (c i).val.continuous).subtype_mk _⟩
  have hq (i : ι) : (D.punctureInclusion hP).comp (q i) = (c i).val := by
    ext z
    rfl
  have hi (i : ι) : Function.Injective (q i) := by
    intro z w he
    apply (c i).property.1
    apply Subtype.ext
    exact congrArg (fun x : D.Carrier => x.val) he
  let d (i : ι) : EssentialSimpleCircle D.Carrier :=
    ⟨q i, hi i, by
      intro hn
      apply (c i).property.2
      have hh := hn.comp_right (D.punctureInclusion hP)
      rwa [hq i] at hh⟩
  exact ⟨D, hP, hD, hcard, d, hq⟩

end LowDimensionalTopology.Geometry.Surfaces
