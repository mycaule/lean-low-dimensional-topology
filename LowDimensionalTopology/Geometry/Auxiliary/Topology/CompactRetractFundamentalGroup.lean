/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI

The finite local-cover argument is adapted to a compact image from the fixed
DifferentialGeometry source recorded in External/DifferentialGeometry/README.md.
The retraction consumer and endpoint transport are added in this project.
-/
module

public import LowDimensionalTopology.External.DifferentialGeometry.CompactFundamentalGroup

/-! # Fundamental groups of actual compact retracts

The ambient space is metrizable and strongly locally contractible. The compact
retract itself is not assumed to carry an independently supplied local atlas.
All generators are obtained by applying the actual retraction to ambient paths.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Metric CategoryTheory
open scoped Topology

namespace LowDimensionalTopology.Geometry.Auxiliary

universe u v

/-- A finite cover of a compact image by genuine ambient path connected open
sets, with every intersecting pair in one ambient simply connected set. -/
theorem exists_finite_pairwise_cover_of_compact_image
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {Y : Type v} [MetricSpace Y] [StronglyLocallyContractibleSpace Y]
    (j : C(X, Y)) :
    ∃ (ι : Type u) (_ : Fintype ι) (V : ι → Set Y),
      (∀ i, IsOpen (V i) ∧ IsPathConnected (V i)) ∧
      (⋃ i, j ⁻¹' V i) = univ ∧
      ∀ i k, (V i ∩ V k).Nonempty →
        ∃ W : Set Y, SimplyConnectedSpace W ∧ V i ∪ V k ⊆ W := by
  classical
  have hc : ∀ x : X, ∃ A : Set Y, A ∈ 𝓝 (j x) ∧ ContractibleSpace A :=
    fun x => (contractible_basis (j x)).ex_mem
  choose A hA hAc using hc
  have hcover : range j ⊆ ⋃ x, interior (A x) := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hA x)⟩
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_range j.continuous)
    (fun x => isOpen_interior (s := A x)) hcover
  have hv : ∀ x : X, ∃ V : Set Y,
      (IsOpen V ∧ j x ∈ V ∧ IsPathConnected V) ∧ V ⊆ ball (j x) (r / 4) := by
    intro x
    exact (isOpen_isPathConnected_basis (j x)).mem_iff.mp (ball_mem_nhds (j x) (by positivity))
  choose V hV hsmall using hv
  obtain ⟨t, ht⟩ := (isCompact_range j.continuous).elim_finite_subcover V
    (fun x => (hV x).1) (by
      rintro _ ⟨x, rfl⟩
      exact mem_iUnion.mpr ⟨x, (hV x).2.1⟩)
  refine ⟨↥t, inferInstance, fun i => V i.val, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hV i.val).1, (hV i.val).2.2⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht (mem_range_self x))
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  · intro i k hik
    obtain ⟨z, hzi, hzk⟩ := hik
    obtain ⟨a, ha⟩ := hball (j i.val) (mem_range_self i.val)
    let : ContractibleSpace (A a) := hAc a
    refine ⟨A a, SimplyConnectedSpace.ofContractible _, ?_⟩
    apply Subset.trans _ (ha.trans interior_subset)
    rintro q (hqi | hqk)
    · have hq := hsmall i.val hqi
      rw [mem_ball] at hq ⊢
      linarith
    · have hq := hsmall k.val hqk
      have hzk' := hsmall k.val hzk
      have hzi' := hsmall i.val hzi
      rw [mem_ball] at hq hzk' hzi' ⊢
      have htri := (dist_triangle q (j k.val) (j i.val)).trans
        (add_le_add_right (dist_triangle (j k.val) z (j i.val)) _)
      rw [dist_comm (j k.val) z] at htri
      linarith

set_option backward.isDefEq.respectTransparency false in
/-- The genuine groupoid maps of a retraction commute with endpoint transport. -/
theorem retraction_map_naturality
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (j : C(X, Y)) (r : C(Y, X)) (hr : ∀ x, r (j x) = x)
    {a b : X} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) :
    (FundamentalGroupoid.map r).map ((FundamentalGroupoid.map j).map p) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (hr b)) =
      eqToHom (congrArg FundamentalGroupoid.mk (hr a)) ≫ p := by
  have hcast :
      Path.Homotopic.Quotient.cast
        ((FundamentalGroupoid.map r).map ((FundamentalGroupoid.map j).map p))
        (hr a).symm (hr b).symm = p := by
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      change Path.Homotopic.Quotient.mk
          (((p.map j.continuous).map r.continuous).cast (hr a).symm (hr b).symm) =
        Path.Homotopic.Quotient.mk p
      congr 1
      ext t
      exact hr (p t)
  have hc := FundamentalGroupoid.conj_eqToHom
    (p := (FundamentalGroupoid.map r).map ((FundamentalGroupoid.map j).map p))
    (hr a).symm (hr b).symm
  rw [hcast] at hc
  have hh := congrArg (fun f => eqToHom (congrArg FundamentalGroupoid.mk (hr a)) ≫ f) hc
  simpa [Category.assoc] using hh

namespace CompactRetract

open GC.Topology DifferentialGeometry.Topology.VanKampen

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    {Y : Type v} [TopologicalSpace Y]
    (j : C(X, Y)) (r : C(Y, X)) (hr : ∀ x, r (j x) = x)
    {ι : Type*} (V : ι → Set Y) [∀ i, PathConnectedSpace (V i)] (x₀ : X)

/-- A genuine path in the retract to the image of the chosen ambient center. -/
def anchor (i : ι) :
    FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (r (coverCenter V i).val) :=
  ⟦PathConnectedSpace.somePath x₀ (r (coverCenter V i).val)⟧

/-- A genuine ambient path in one of the small open sets. -/
def inner (i : ι) (x : j ⁻¹' V i) :
    FundamentalGroupoid.mk (coverCenter V i).val ⟶ FundamentalGroupoid.mk (j x.val) :=
  (FundamentalGroupoid.map (subsetToAmbient (V i))).map
    (coverInnerPath V i ⟨j x.val, x.property⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The chosen ambient path is mapped by the actual retraction, with its actual
endpoint identified using the pointwise retraction equality. -/
def path (i : ι) (x : j ⁻¹' V i) :
    FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x.val :=
  anchor r V x₀ i ≫ (FundamentalGroupoid.map r).map (inner j V i x) ≫
    eqToHom (congrArg FundamentalGroupoid.mk (hr x.val))

set_option backward.isDefEq.respectTransparency false in
/-- Ambient simple connectivity makes these actual retract paths coherent. -/
theorem coherent
    (hpair : ∀ i k, (V i ∩ V k).Nonempty →
      ∃ W : Set Y, SimplyConnectedSpace W ∧ V i ∪ V k ⊆ W)
    (i : ι) (x y : j ⁻¹' V i)
    (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    path j r hr V x₀ i x ≫
        (FundamentalGroupoid.map (subsetToAmbient (j ⁻¹' V i))).map p =
      path j r hr V x₀ i y := by
  obtain ⟨W, hW, hsub⟩ := hpair i i ⟨(coverCenter V i).val,
    (coverCenter V i).property, (coverCenter V i).property⟩
  let : SimplyConnectedSpace W := hW
  have hVi : V i ⊆ W := fun _ hx => hsub (Or.inl hx)
  let ji : C(j ⁻¹' V i, V i) :=
    ⟨fun z => ⟨j z.val, z.property⟩, (j.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let q := (FundamentalGroupoid.map ji).map p
  have he := inclusion_paths_eq_of_simplyConnected hVi
    (coverInnerPath V i ⟨j x.val, x.property⟩ ≫ q)
    (coverInnerPath V i ⟨j y.val, y.property⟩)
  have hq : (FundamentalGroupoid.map (subsetToAmbient (V i))).map q =
      (FundamentalGroupoid.map j).map
        ((FundamentalGroupoid.map (subsetToAmbient (j ⁻¹' V i))).map p) := by
    induction p using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  rw [Functor.map_comp, hq] at he
  have heR := congrArg (fun f => (FundamentalGroupoid.map r).map f) he
  simp only [Functor.map_comp] at heR
  have hh := congrArg (fun f => anchor r V x₀ i ≫ f ≫
    eqToHom (congrArg FundamentalGroupoid.mk (hr y.val))) heR
  simpa only [path, inner, Category.assoc, retraction_map_naturality j r hr] using hh

set_option backward.isDefEq.respectTransparency false in
/-- Switches agree on each full overlap because both genuine ambient paths
live in one simply connected set before applying the retraction. -/
theorem overlap
    (hpair : ∀ i k, (V i ∩ V k).Nonempty →
      ∃ W : Set Y, SimplyConnectedSpace W ∧ V i ∪ V k ⊆ W)
    (i k : ι) (x y : ↥((j ⁻¹' V i) ∩ (j ⁻¹' V k))) :
    FundamentalGroup.fromArrow (path j r hr V x₀ i ⟨x.val, x.property.1⟩ ≫
      Groupoid.inv (path j r hr V x₀ k ⟨x.val, x.property.2⟩)) =
    FundamentalGroup.fromArrow (path j r hr V x₀ i ⟨y.val, y.property.1⟩ ≫
      Groupoid.inv (path j r hr V x₀ k ⟨y.val, y.property.2⟩)) := by
  apply End.ext
  obtain ⟨W, hW, hsub⟩ := hpair i k ⟨j x.val, x.property⟩
  let : SimplyConnectedSpace W := hW
  have hVi : V i ⊆ W := fun _ hx => hsub (Or.inl hx)
  have hVk : V k ⊆ W := fun _ hx => hsub (Or.inr hx)
  let Fi := FundamentalGroupoid.map (ContinuousMap.inclusion hVi)
  let Fk := FundamentalGroupoid.map (ContinuousMap.inclusion hVk)
  let a : W := ⟨(coverCenter V i).val, hVi (coverCenter V i).property⟩
  let b : W := ⟨(coverCenter V k).val, hVk (coverCenter V k).property⟩
  let middle (z : ↥((j ⁻¹' V i) ∩ (j ⁻¹' V k))) :
      FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
    Fi.map (X := FundamentalGroupoid.mk (coverCenter V i))
      (Y := FundamentalGroupoid.mk (⟨j z.val, z.property.1⟩ : V i))
      (coverInnerPath V i ⟨j z.val, z.property.1⟩) ≫
      Groupoid.inv (Fk.map (X := FundamentalGroupoid.mk (coverCenter V k))
        (Y := FundamentalGroupoid.mk (⟨j z.val, z.property.2⟩ : V k))
        (coverInnerPath V k ⟨j z.val, z.property.2⟩))
  have he : middle x = middle y :=
    (inferInstance : Subsingleton (Path.Homotopic.Quotient a b)).elim _ _
  have hm := congrArg (fun f : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b =>
    (FundamentalGroupoid.map (subsetToAmbient W)).map f) he
  simp only [middle, Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
    Fi, Fk, map_inclusion_toAmbient] at hm
  have hmR := congrArg (fun f => (FundamentalGroupoid.map r).map f) hm
  simp only [Functor.map_comp, Functor.map_inv] at hmR
  have hh := congrArg (fun f => anchor r V x₀ i ≫ f ≫ Groupoid.inv (anchor r V x₀ k)) hmR
  simpa [path, inner, Groupoid.inv_eq_inv, Category.assoc] using hh

end CompactRetract

set_option backward.isDefEq.respectTransparency false in
/-- A genuine compact retract of a metrizable strongly locally contractible
space has finitely generated actual fundamental group. No independent local
contractibility certificate is required on the retract. -/
theorem compact_retract_fundamentalGroup_fg
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [PathConnectedSpace X]
    {Y : Type v} [MetricSpace Y] [StronglyLocallyContractibleSpace Y]
    (j : C(X, Y)) (r : C(Y, X)) (hr : ∀ x, r (j x) = x) (x₀ : X) :
    Group.FG (FundamentalGroup X x₀) := by
  obtain ⟨ι, hι, V, hV, hcover, hpair⟩ := exists_finite_pairwise_cover_of_compact_image j
  let : Fintype ι := hι
  let : ∀ i, PathConnectedSpace (V i) := fun i =>
    isPathConnected_iff_pathConnectedSpace.mp (hV i).2
  let C : GC.Topology.CoverConnectors (fun i => j ⁻¹' V i) x₀ :=
    { path := CompactRetract.path j r hr V x₀
      coherent := CompactRetract.coherent j r hr V x₀ hpair
      overlap := CompactRetract.overlap j r hr V x₀ hpair }
  exact C.groupFG (fun i => (hV i).1.preimage j.continuous) hcover

end LowDimensionalTopology.Geometry.Auxiliary
