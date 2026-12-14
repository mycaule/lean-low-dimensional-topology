/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI

Adapted from qinz1yang/differential-geometry, revision
13c41a632efb8fbf93101c8a20f2a9214ab33240 (Apache-2.0).
Source modules: Topology/FundamentalGroup/FiniteGeneration/{FiniteLocalCover,
CoverSubdivision,FiniteCoverGroups,CoverConnectors,CompactFundamentalGroup};
and selected definitions from Topology/VanKampen/{Subdivision,CoveredPath,
FullGroupoid,TorsionFreeCover}, under DifferentialGeometry/.
Port changes: only the needed path helpers are retained, imports use current
Mathlib, module visibility is explicit, and transparency options are local.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic

/-! # Finite generation of the actual fundamental group of a compact space

The finite generators are actual switches between paths in a finite local
cover. Every intersecting pair lies in one genuine simply connected set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric CategoryTheory unitInterval
open scoped unitInterval Topology
namespace DifferentialGeometry.Topology.VanKampen
universe u
set_option backward.isDefEq.respectTransparency false in
noncomputable def standardTime (n : ℕ) (i : Fin (n + 1)) : I :=
  ⟨(i : ℝ) / (n : ℝ), unitInterval.div_mem (by positivity) (by positivity) (by
    exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem standardTime_zero (n : ℕ) : standardTime n 0 = 0 := by
  ext
  simp [standardTime]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem standardTime_last {n : ℕ} (hn : 0 < n) : standardTime n (Fin.last n) = 1 := by
  ext
  simp [standardTime, Nat.ne_of_gt hn]

set_option backward.isDefEq.respectTransparency false in
theorem standardTime_castSucc_le_succ {n : ℕ} (hn : 0 < n) (i : Fin n) :
    standardTime n i.castSucc ≤ standardTime n i.succ := by
  rw [← Subtype.coe_le_coe]
  simp only [standardTime, Subtype.coe_mk]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)

set_option backward.isDefEq.respectTransparency false in
theorem standardTime_succ_sub_castSucc {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (standardTime n i.succ : ℝ) - standardTime n i.castSucc = 1 / (n : ℝ) := by
  simp only [standardTime, Subtype.coe_mk, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  field_simp [Nat.ne_of_gt hn]
  ring

set_option backward.isDefEq.respectTransparency false in
noncomputable def standardSubpath {X : Type u} [TopologicalSpace X] {a b : X}
    (p : Path a b) {n : ℕ} (i : Fin n) :
    Path (p (standardTime n i.castSucc)) (p (standardTime n i.succ)) :=
  p.subpath (standardTime n i.castSucc) (standardTime n i.succ)

set_option backward.isDefEq.respectTransparency false in
noncomputable def standardConcat {X : Type u} [TopologicalSpace X] {a b : X}
    (p : Path a b) {n : ℕ} (hn : 0 < n) : Path a b :=
  (Path.concat (p ∘ standardTime n) (standardSubpath p)).cast
    (by simp) (by simp [standardTime_last hn])

set_option backward.isDefEq.respectTransparency false in
theorem standardConcat_quotient_eq {X : Type u} [TopologicalSpace X] {a b : X}
    (p : Path a b) {n : ℕ} (hn : 0 < n) :
    Path.Homotopic.Quotient.mk (standardConcat p hn) = Path.Homotopic.Quotient.mk p := by
  rw [Path.Homotopic.Quotient.eq]
  let hx : a = p (standardTime n 0) := by simp
  let hy : b = p (standardTime n (Fin.last n)) := by simp [standardTime_last hn]
  have h := Path.Homotopic.concat_subpath p (standardTime n)
  have hcast :
      ((Path.concat (p ∘ standardTime n) (standardSubpath p)).cast hx hy).Homotopic
        ((p.subpath (standardTime n 0) (standardTime n (Fin.last n))).cast hx hy) :=
    h.pathCast hx hy
  have hright :
      (p.subpath (standardTime n 0) (standardTime n (Fin.last n))).cast hx hy = p := by
    ext s
    simp [Path.subpath, standardTime_last hn]
  rw [hright] at hcast
  simpa only [standardConcat] using hcast

namespace Path
set_option backward.isDefEq.respectTransparency false in
theorem dist_standardTime_le {n : ℕ} (hn : 0 < n) (i : Fin n) (t : I)
    (ht : t ∈ Icc (standardTime n i.castSucc) (standardTime n i.succ)) :
    dist (standardTime n i.castSucc) t ≤ 1 / (n : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos, neg_sub]
  · calc
      (t : ℝ) - standardTime n i.castSucc ≤
          standardTime n i.succ - standardTime n i.castSucc := by
        exact sub_le_sub_right (by exact_mod_cast ht.2) _
      _ = 1 / (n : ℝ) := standardTime_succ_sub_castSucc hn i
  · exact sub_nonpos.mpr (by exact_mod_cast ht.1)

end Path
set_option backward.isDefEq.respectTransparency false in
def subsetToAmbient {X : Type u} [TopologicalSpace X] (A : Set X) : C(A, X) where
  toFun x := x.1
  continuous_toFun := continuous_subtype_val

set_option backward.isDefEq.respectTransparency false in
/-- The actual path with its range restricted to a set. -/
def pathIn {X : Type u} [TopologicalSpace X] (A : Set X) {a b : X}
    (p : _root_.Path a b) (hp : range p ⊆ A) :
    _root_.Path (⟨a, hp ⟨0, p.source⟩⟩ : A) (⟨b, hp ⟨1, p.target⟩⟩ : A) where
  toFun t := ⟨p t, hp ⟨t, rfl⟩⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

set_option backward.isDefEq.respectTransparency false in
def conjugationFunctor
    {C : Type*} [Groupoid C] (b : C) (q : ∀ x : C, b ⟶ x) :
    C ⥤ SingleObj (End b) where
  obj _ := SingleObj.star _
  map {x y} f := End.of (q x ≫ f ≫ Groupoid.inv (q y) : b ⟶ b)
  map_id x := by
    apply End.ext
    change q x ≫ 𝟙 x ≫ Groupoid.inv (q x) = 𝟙 b
    simp
  map_comp {x y z} f g := by
    apply End.ext
    change q x ≫ (f ≫ g) ≫ Groupoid.inv (q z) =
      (q x ≫ f ≫ Groupoid.inv (q y)) ≫ (q y ≫ g ≫ Groupoid.inv (q z))
    simp [Category.assoc]

end DifferentialGeometry.Topology.VanKampen
noncomputable section
open Set Filter Metric
open scoped Topology
namespace GC.Topology
universe u v

set_option backward.isDefEq.respectTransparency false in
theorem normed_stronglyLocallyContractible (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : StronglyLocallyContractibleSpace E := by
  apply StronglyLocallyContractibleSpace.of_bases (fun x : E => nhds_basis_ball)
  intro x r hr
  exact (convex_ball x r).contractibleSpace ⟨x, mem_ball_self hr⟩

set_option backward.isDefEq.respectTransparency false in
theorem charted_stronglyLocallyContractible (H : Type v) [TopologicalSpace H]
    [StronglyLocallyContractibleSpace H] (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] : StronglyLocallyContractibleSpace X := by
  have hb : ∀ x : X, (𝓝 x).HasBasis
      (fun s : Set H => s ∈ 𝓝 (chartAt H x x) ∧ ContractibleSpace s ∧
        s ⊆ (chartAt H x).target) (fun s => (chartAt H x).symm '' s) := by
    intro x
    rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
    exact ((contractible_basis (chartAt H x x)).hasBasis_self_subset
      (chart_target_mem_nhds H x)).map _
  apply StronglyLocallyContractibleSpace.of_bases hb
  rintro x s ⟨hs, hc, hsub⟩
  let : ContractibleSpace s := hc
  exact ((chartAt H x).symm.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_pairwise_simplyConnected_cover (X : Type u)
    [MetricSpace X] [CompactSpace X] [StronglyLocallyContractibleSpace X] :
    ∃ (ι : Type u) (_ : Fintype ι) (V : ι → Set X),
      (∀ i, IsOpen (V i) ∧ IsPathConnected (V i)) ∧ (⋃ i, V i) = univ ∧
      ∀ i j, (V i ∩ V j).Nonempty →
        ∃ W : Set X, SimplyConnectedSpace W ∧ V i ∪ V j ⊆ W := by
  classical
  have hc : ∀ x : X, ∃ A : Set X, A ∈ 𝓝 x ∧ ContractibleSpace A :=
    fun x => (contractible_basis x).ex_mem
  choose A hA hAc using hc
  have hcover : (univ : Set X) ⊆ ⋃ x, interior (A x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hA x)⟩
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => isOpen_interior (s := A x)) hcover
  have hv : ∀ x : X, ∃ V : Set X,
      (IsOpen V ∧ x ∈ V ∧ IsPathConnected V) ∧ V ⊆ ball x (r / 4) := by
    intro x
    exact (isOpen_isPathConnected_basis x).mem_iff.mp (ball_mem_nhds x (by positivity))
  choose V hV hsmall using hv
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hV x).1) (by
    intro x _
    exact mem_iUnion.mpr ⟨x, (hV x).2.1⟩)
  refine ⟨↥t, inferInstance, fun i => V i.val, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hV i.val).1, (hV i.val).2.2⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  · intro i j hij
    obtain ⟨z, hzi, hzj⟩ := hij
    obtain ⟨a, ha⟩ := hball i.val (mem_univ _)
    let : ContractibleSpace (A a) := hAc a
    refine ⟨A a, SimplyConnectedSpace.ofContractible _, ?_⟩
    apply Subset.trans _ (ha.trans interior_subset)
    rintro q (hqi | hqj)
    · have hq := hsmall i.val hqi
      rw [mem_ball] at hq ⊢
      linarith
    · have hq := hsmall j.val hqj
      have hzj' := hsmall j.val hzj
      have hzi' := hsmall i.val hzi
      rw [mem_ball] at hq hzj' hzi' ⊢
      have htri := (dist_triangle q j.val i.val).trans
        (add_le_add_right (dist_triangle j.val z i.val) _)
      rw [dist_comm j.val z] at htri
      linarith

end GC.Topology

noncomputable section
open Set Metric CategoryTheory
open scoped unitInterval
open DifferentialGeometry.Topology.VanKampen
namespace GC.Topology
universe u v w

set_option backward.isDefEq.respectTransparency false in
theorem exists_indexed_covered_subdivision {X : Type u} [TopologicalSpace X]
    {ι : Type v} (V : ι → Set X) (hopen : ∀ i, IsOpen (V i))
    (hcover : (⋃ i, V i) = univ) {a b : X} (p : _root_.Path a b) :
    ∃ n : ℕ, 0 < n ∧ ∀ j : Fin n, ∃ i, range (standardSubpath p j) ⊆ V i := by
  have hc : (univ : Set unitInterval) ⊆ ⋃ i, p ⁻¹' V i := by
    intro t _
    have ht : p t ∈ ⋃ i, V i := hcover ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (hopen i).preimage p.continuous) hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hmesh : 1 / (n : ℝ) < δ := by simpa [n] using hm
  refine ⟨n, hn, ?_⟩
  intro j
  obtain ⟨i, hi⟩ := hball (standardTime n j.castSucc) (mem_univ _)
  refine ⟨i, ?_⟩
  rw [standardSubpath, _root_.Path.range_subpath_of_le _ _ _
    (standardTime_castSucc_le_succ hn j)]
  rintro _ ⟨t, ht, rfl⟩
  apply hi
  rw [mem_ball]
  simpa [dist_comm] using (Path.dist_standardTime_le hn j t ht).trans_lt hmesh

set_option backward.isDefEq.respectTransparency false in
theorem functor_concat_mem {X : Type u} [TopologicalSpace X] {G : Type w} [Group G]
    (F : FundamentalGroupoid X ⥤ SingleObj G) (S : Subgroup G)
    {n : ℕ} (x : Fin (n + 1) → X)
    (p : ∀ i : Fin n, _root_.Path (x i.castSucc) (x i.succ))
    (hp : ∀ i, F.map (show FundamentalGroupoid.mk (x i.castSucc) ⟶
      FundamentalGroupoid.mk (x i.succ) from ⟦p i⟧) ∈ S) :
    F.map (show FundamentalGroupoid.mk (x 0) ⟶ FundamentalGroupoid.mk (x (Fin.last n))
      from ⟦_root_.Path.concat x p⟧) ∈ S := by
  induction n with
  | zero =>
    simp only [_root_.Path.concat_zero]
    change F.map (𝟙 (FundamentalGroupoid.mk (x 0))) ∈ S
    rw [CategoryTheory.Functor.map_id]
    exact S.one_mem
  | succ n ih =>
    rw [_root_.Path.concat_succ]
    change F.map ((show FundamentalGroupoid.mk (x 0) ⟶ FundamentalGroupoid.mk (x (Fin.last n).castSucc)
      from ⟦_root_.Path.concat (x ∘ Fin.castSucc) (fun i => p i.castSucc)⟧) ≫
        (show FundamentalGroupoid.mk (x (Fin.last n).castSucc) ⟶
          FundamentalGroupoid.mk (x (Fin.last (n + 1))) from ⟦p (Fin.last n)⟧)) ∈ S
    rw [Functor.map_comp]
    exact S.mul_mem (hp (Fin.last n))
      (ih (x ∘ Fin.castSucc) (fun i => p i.castSucc) (fun i => hp i.castSucc))

set_option backward.isDefEq.respectTransparency false in
theorem functor_map_pathCast {X : Type u} [TopologicalSpace X] {G : Type w} [Group G]
    (F : FundamentalGroupoid X ⥤ SingleObj G) {a b a' b' : X}
    (p : _root_.Path a b) (ha : a' = a) (hb : b' = b) :
    F.map (show FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk b'
      from ⟦p.cast ha hb⟧) =
    F.map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) := by
  subst a'
  subst b'
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem functor_path_mem_of_cover {X : Type u} [TopologicalSpace X]
    {ι : Type v} (V : ι → Set X) (hopen : ∀ i, IsOpen (V i))
    (hcover : (⋃ i, V i) = univ) {G : Type w} [Group G]
    (F : FundamentalGroupoid X ⥤ SingleObj G) (S : Subgroup G)
    (hlocal : ∀ i {a b : X} (p : _root_.Path a b), range p ⊆ V i →
      F.map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) ∈ S)
    {a b : X} (p : _root_.Path a b) :
    F.map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) ∈ S := by
  change F.map (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk b)
    (Path.Homotopic.Quotient.mk p) ∈ S
  obtain ⟨n, hn, hcov⟩ := exists_indexed_covered_subdivision V hopen hcover p
  have hchain := functor_concat_mem F S (p ∘ standardTime n) (standardSubpath p) (by
    intro j
    obtain ⟨i, hi⟩ := hcov j
    exact hlocal i _ hi)
  have he := congrArg (fun f : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b => F.map f)
    (standardConcat_quotient_eq p hn)
  have hstd : F.map (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk b)
      (Path.Homotopic.Quotient.mk (standardConcat p hn)) ∈ S := by
    change F.map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from
      ⟦(_root_.Path.concat (p ∘ standardTime n) (standardSubpath p)).cast _ _⟧) ∈ S
    have hc := functor_map_pathCast F (_root_.Path.concat (p ∘ standardTime n) (standardSubpath p))
      (show a = p (standardTime n 0) from by simp)
      (show b = p (standardTime n (Fin.last n)) from by simp [standardTime_last hn])
    exact hc.symm ▸ hchain
  exact he ▸ hstd

end GC.Topology

noncomputable section
open Set CategoryTheory
open DifferentialGeometry.Topology.VanKampen
namespace GC.Topology
universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v} (V : ι → Set X) (x₀ : X)

set_option backward.isDefEq.respectTransparency false in
structure CoverConnectors where
  path : ∀ i (x : V i), FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x.val
  coherent : ∀ i (x y : V i)
    (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y),
    path i x ≫ (FundamentalGroupoid.map (subsetToAmbient (V i))).map p = path i y
  overlap : ∀ i j (x y : ↥(V i ∩ V j)),
    (FundamentalGroup.fromArrow (path i ⟨x.val, x.property.1⟩ ≫
      Groupoid.inv (path j ⟨x.val, x.property.2⟩)) :
      FundamentalGroup X x₀) =
    (FundamentalGroup.fromArrow (path i ⟨y.val, y.property.1⟩ ≫
      Groupoid.inv (path j ⟨y.val, y.property.2⟩)) :
      FundamentalGroup X x₀)

namespace CoverConnectors
variable {V x₀} (C : CoverConnectors V x₀)

set_option backward.isDefEq.respectTransparency false in
def switch (i j : ι) (x : ↥(V i ∩ V j)) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromArrow
    (C.path i ⟨x.val, x.property.1⟩ ≫ Groupoid.inv (C.path j ⟨x.val, x.property.2⟩))

set_option backward.isDefEq.respectTransparency false in
noncomputable def generator (i j : ι) : FundamentalGroup X x₀ := by
  classical
  exact if h : (V i ∩ V j).Nonempty then C.switch i j ⟨h.choose, h.choose_spec⟩ else 1

set_option backward.isDefEq.respectTransparency false in
theorem switch_mem_closure (i j : ι) (x : ↥(V i ∩ V j)) :
    C.switch i j x ∈ Subgroup.closure (range (fun k : ι × ι => C.generator k.1 k.2)) := by
  classical
  have h : (V i ∩ V j).Nonempty := ⟨x.val, x.property⟩
  have he : C.generator i j = C.switch i j x := by
    simp only [generator, dite_eq_left h]
    exact C.overlap i j _ x
  rw [← he]
  exact Subgroup.subset_closure (mem_range_self (i,j))

set_option backward.isDefEq.respectTransparency false in
noncomputable def pointIndex (hcover : (⋃ i, V i) = univ) (x : X) : ι :=
  (mem_iUnion.mp (show x ∈ ⋃ i, V i from hcover.symm ▸ mem_univ x)).choose

omit [TopologicalSpace X] in
set_option backward.isDefEq.respectTransparency false in
theorem mem_pointIndex (hcover : (⋃ i, V i) = univ) (x : X) :
    x ∈ V (pointIndex hcover x) :=
  (mem_iUnion.mp (show x ∈ ⋃ i, V i from hcover.symm ▸ mem_univ x)).choose_spec

set_option backward.isDefEq.respectTransparency false in
noncomputable def globalPath (hcover : (⋃ i, V i) = univ) (x : X) :
    FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x :=
  C.path (pointIndex hcover x) ⟨x, mem_pointIndex hcover x⟩

set_option backward.isDefEq.respectTransparency false in
noncomputable def loopFunctor (hcover : (⋃ i, V i) = univ) :
    FundamentalGroupoid X ⥤ SingleObj (FundamentalGroup X x₀) :=
  conjugationFunctor (FundamentalGroupoid.mk x₀) (fun x => C.globalPath hcover x.as)

set_option backward.isDefEq.respectTransparency false in
theorem local_difference_mem (hcover : (⋃ i, V i) = univ) (i : ι) (x : V i) :
    (FundamentalGroup.fromArrow
      (C.path i x ≫ Groupoid.inv (C.globalPath hcover x.val)) : FundamentalGroup X x₀) ∈
      Subgroup.closure (range (fun k : ι × ι => C.generator k.1 k.2)) :=
  C.switch_mem_closure i (pointIndex hcover x.val)
    ⟨x.val, x.property, mem_pointIndex hcover x.val⟩

set_option backward.isDefEq.respectTransparency false in
theorem local_path_mem (hcover : (⋃ i, V i) = univ) (i : ι)
    {a b : X} (p : _root_.Path a b) (hp : range p ⊆ V i) :
    (C.loopFunctor hcover).map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b
      from ⟦p⟧) ∈ Subgroup.closure (range (fun k : ι × ι => C.generator k.1 k.2)) := by
  let x : V i := ⟨a, hp ⟨0, p.source⟩⟩
  let y : V i := ⟨b, hp ⟨1, p.target⟩⟩
  let q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦pathIn (V i) p hp⟧
  have hq := C.coherent i x y q
  have hmap : (FundamentalGroupoid.map (subsetToAmbient (V i))).map q =
      (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) := by
    change ⟦(pathIn (V i) p hp).map continuous_subtype_val⟧ = ⟦p⟧
    congr 1
  rw [hmap] at hq
  let dx : FundamentalGroup X x₀ := FundamentalGroup.fromArrow
    (C.path i x ≫ Groupoid.inv (C.globalPath hcover a))
  let dy : FundamentalGroup X x₀ := FundamentalGroup.fromArrow
    (C.path i y ≫ Groupoid.inv (C.globalPath hcover b))
  have he : (C.loopFunctor hcover).map
      (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) =
      dy * dx⁻¹ := by
    apply End.ext
    change C.globalPath hcover a ≫ ⟦p⟧ ≫ Groupoid.inv (C.globalPath hcover b) =
      Groupoid.inv (C.path i x ≫ Groupoid.inv (C.globalPath hcover a)) ≫
        (C.path i y ≫ Groupoid.inv (C.globalPath hcover b))
    rw [← hq]
    simp [Category.assoc]
  let S : Subgroup (FundamentalGroup X x₀) :=
    Subgroup.closure (range (fun k : ι × ι => C.generator k.1 k.2))
  have hm : dy * dx⁻¹ ∈ S := S.mul_mem (C.local_difference_mem hcover i y)
    (S.inv_mem (C.local_difference_mem hcover i x))
  exact he.symm ▸ hm

include C in
set_option backward.isDefEq.respectTransparency false in
theorem groupFG [Finite ι] (hopen : ∀ i, IsOpen (V i))
    (hcover : (⋃ i, V i) = univ) : Group.FG (FundamentalGroup X x₀) := by
  classical
  let R := range (fun k : ι × ι => C.generator k.1 k.2)
  let S := Subgroup.closure R
  apply Group.fg_iff.mpr
  refine ⟨R, ?_, finite_range _⟩
  apply top_unique
  intro g _
  let d : FundamentalGroup X x₀ := FundamentalGroup.fromArrow (C.globalPath hcover x₀)
  let q : FundamentalGroup X x₀ := FundamentalGroup.fromArrow
    (Groupoid.inv d.toArrow ≫ g.toArrow ≫ d.toArrow)
  have h := functor_path_mem_of_cover V hopen hcover (C.loopFunctor hcover) S
    (by intro i a b p hp; exact C.local_path_mem hcover i p hp) q.toPath.out
  have he : (C.loopFunctor hcover).map
      (show FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀ from ⟦q.toPath.out⟧) = g := by
    rw [Quotient.out_eq]
    apply End.ext
    change d.toArrow ≫ (Groupoid.inv d.toArrow ≫ g.toArrow ≫ d.toArrow) ≫
      Groupoid.inv d.toArrow = g.toArrow
    simp [Category.assoc]
  exact he ▸ h

end CoverConnectors
end GC.Topology

noncomputable section
open Set CategoryTheory
open DifferentialGeometry.Topology.VanKampen
namespace GC.Topology
universe u v
variable {X : Type u} [TopologicalSpace X]

set_option backward.isDefEq.respectTransparency false in
theorem map_inclusion_toAmbient {A W : Set X} (hAW : A ⊆ W) {x y : A}
    (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    (FundamentalGroupoid.map (subsetToAmbient W)).map
      ((FundamentalGroupoid.map (ContinuousMap.inclusion hAW)).map p) =
    (FundamentalGroupoid.map (subsetToAmbient A)).map p := by
  refine Quotient.inductionOn p ?_
  intro p
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem inclusion_paths_eq_of_simplyConnected {A W : Set X} (hAW : A ⊆ W)
    [SimplyConnectedSpace W] {x y : A}
    (p q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    (FundamentalGroupoid.map (subsetToAmbient A)).map p =
    (FundamentalGroupoid.map (subsetToAmbient A)).map q := by
  let F := FundamentalGroupoid.map (ContinuousMap.inclusion hAW)
  have he : F.map p = F.map q :=
    (inferInstance : Subsingleton (Path.Homotopic.Quotient
      (⟨x.val, hAW x.property⟩ : W) (⟨y.val, hAW y.property⟩ : W))).elim _ _
  have hm := congrArg (fun f => (FundamentalGroupoid.map (subsetToAmbient W)).map f) he
  simpa only [F, map_inclusion_toAmbient] using hm

section Construction
variable [PathConnectedSpace X] {ι : Type v} (V : ι → Set X)
  [∀ i, PathConnectedSpace (V i)] (x₀ : X)

set_option backward.isDefEq.respectTransparency false in
noncomputable def coverCenter (i : ι) : V i := Classical.choice inferInstance

set_option backward.isDefEq.respectTransparency false in
noncomputable def coverInnerPath (i : ι) (x : V i) :
    FundamentalGroupoid.mk (coverCenter V i) ⟶ FundamentalGroupoid.mk x :=
  ⟦PathConnectedSpace.somePath (coverCenter V i) x⟧

set_option backward.isDefEq.respectTransparency false in
noncomputable def coverAnchor (i : ι) :
    FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (coverCenter V i).val :=
  ⟦PathConnectedSpace.somePath x₀ (coverCenter V i).val⟧

set_option backward.isDefEq.respectTransparency false in
noncomputable def actualCoverPath (i : ι) (x : V i) :
    FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x.val :=
  coverAnchor V x₀ i ≫ (FundamentalGroupoid.map (subsetToAmbient (V i))).map
    (coverInnerPath V i x)

variable (hpair : ∀ i j, (V i ∩ V j).Nonempty →
  ∃ W : Set X, SimplyConnectedSpace W ∧ V i ∪ V j ⊆ W)

include hpair in
set_option backward.isDefEq.respectTransparency false in
theorem actualCoverPath_coherent (i : ι) (x y : V i)
    (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    actualCoverPath V x₀ i x ≫ (FundamentalGroupoid.map (subsetToAmbient (V i))).map p =
      actualCoverPath V x₀ i y := by
  obtain ⟨W, hW, hsub⟩ := hpair i i ⟨(coverCenter V i).val,
    (coverCenter V i).property, (coverCenter V i).property⟩
  let : SimplyConnectedSpace W := hW
  have hVi : V i ⊆ W := fun _ hx => hsub (Or.inl hx)
  have he := inclusion_paths_eq_of_simplyConnected hVi
    (coverInnerPath V i x ≫ p) (coverInnerPath V i y)
  unfold actualCoverPath
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, he]

include hpair in
set_option backward.isDefEq.respectTransparency false in
theorem actualCoverPath_overlap (i j : ι) (x y : ↥(V i ∩ V j)) :
    (FundamentalGroup.fromArrow (actualCoverPath V x₀ i ⟨x.val, x.property.1⟩ ≫
      Groupoid.inv (actualCoverPath V x₀ j ⟨x.val, x.property.2⟩)) : FundamentalGroup X x₀) =
    (FundamentalGroup.fromArrow (actualCoverPath V x₀ i ⟨y.val, y.property.1⟩ ≫
      Groupoid.inv (actualCoverPath V x₀ j ⟨y.val, y.property.2⟩)) : FundamentalGroup X x₀) := by
  apply End.ext
  obtain ⟨W, hW, hsub⟩ := hpair i j ⟨x.val, x.property⟩
  let : SimplyConnectedSpace W := hW
  have hVi : V i ⊆ W := fun _ hx => hsub (Or.inl hx)
  have hVj : V j ⊆ W := fun _ hx => hsub (Or.inr hx)
  let Fi := FundamentalGroupoid.map (ContinuousMap.inclusion hVi)
  let Fj := FundamentalGroupoid.map (ContinuousMap.inclusion hVj)
  let a : W := ⟨(coverCenter V i).val, hVi (coverCenter V i).property⟩
  let b : W := ⟨(coverCenter V j).val, hVj (coverCenter V j).property⟩
  let middle (z : ↥(V i ∩ V j)) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
    Fi.map (X := FundamentalGroupoid.mk (coverCenter V i))
      (Y := FundamentalGroupoid.mk (⟨z.val, z.property.1⟩ : V i))
      (coverInnerPath V i ⟨z.val, z.property.1⟩) ≫
      Groupoid.inv (Fj.map (X := FundamentalGroupoid.mk (coverCenter V j))
        (Y := FundamentalGroupoid.mk (⟨z.val, z.property.2⟩ : V j))
        (coverInnerPath V j ⟨z.val, z.property.2⟩))
  have he : middle x = middle y :=
    (inferInstance : Subsingleton (Path.Homotopic.Quotient a b)).elim _ _
  have hm := congrArg (fun f : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b =>
    (FundamentalGroupoid.map (subsetToAmbient W)).map f) he
  simp only [middle, CategoryTheory.Functor.map_comp, Groupoid.inv_eq_inv,
    CategoryTheory.Functor.map_inv, Fi, Fj, map_inclusion_toAmbient] at hm
  have hh := congrArg (fun f => coverAnchor V x₀ i ≫ f ≫ Groupoid.inv (coverAnchor V x₀ j)) hm
  simpa [actualCoverPath, Groupoid.inv_eq_inv, Category.assoc] using hh

set_option backward.isDefEq.respectTransparency false in
def actualCoverConnectors : CoverConnectors V x₀ where
  path := actualCoverPath V x₀
  coherent := actualCoverPath_coherent V x₀ hpair
  overlap := actualCoverPath_overlap V x₀ hpair

include hpair in
set_option backward.isDefEq.respectTransparency false in
theorem groupFG_of_finite_pairwise_cover [Finite ι]
    (hopen : ∀ i, IsOpen (V i)) (hcover : (⋃ i, V i) = univ) :
    Group.FG (FundamentalGroup X x₀) :=
  (actualCoverConnectors V x₀ hpair).groupFG hopen hcover

end Construction
end GC.Topology

noncomputable section
open Set DifferentialGeometry.Topology
open scoped Manifold
namespace GC.Topology
universe u v

set_option backward.isDefEq.respectTransparency false in
theorem compact_metric_fundamentalGroup_fg (X : Type u) [MetricSpace X]
    [CompactSpace X] [StronglyLocallyContractibleSpace X] [PathConnectedSpace X] (x : X) :
    Group.FG (FundamentalGroup X x) := by
  obtain ⟨ι, hι, V, hV, hcover, hpair⟩ := exists_finite_pairwise_simplyConnected_cover X
  let : Fintype ι := hι
  let : ∀ i, PathConnectedSpace (V i) := fun i =>
    isPathConnected_iff_pathConnectedSpace.mp (hV i).2
  exact groupFG_of_finite_pairwise_cover V x hpair (fun i => (hV i).1) hcover

set_option backward.isDefEq.respectTransparency false in
theorem compact_normed_charts_fundamentalGroup_fg
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [CompactSpace X]
    [T2Space X] [PathConnectedSpace X] (x : X) : Group.FG (FundamentalGroup X x) := by
  let : StronglyLocallyContractibleSpace E := normed_stronglyLocallyContractible E
  let : StronglyLocallyContractibleSpace X := charted_stronglyLocallyContractible E X
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace 𝓘(ℝ, E) X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact compact_metric_fundamentalGroup_fg X x

end GC.Topology
