module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FinitePunctureExtension
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.LocallyConstant.Basic

/-! An interior homeomorphism between relatively compact regions preserves
their finite frontier-component families when the interiors approach every
frontier point through connected neighbourhoods. This excludes two intrinsic
boundary copies being identified in an ambient closure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- Cofinal ambient neighbourhoods have connected intersection with the actual
open interior. The condition is on the original topology and original set. -/
def ConnectedInteriorNeighborhoods {X : Type*} [TopologicalSpace X] (U : Set X) : Prop :=
  ∀ x ∈ frontier U, ∀ O ∈ 𝓝 x,
    ∃ W ∈ 𝓝 x, W ⊆ O ∧ IsPreconnected (W ∩ U)

variable {X Y : Type*} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y]
  {U : Set X} {V : Set Y}

omit [T2Space X] in
theorem homeomorph_compact_preimage (e : U ≃ₜ V) (F : X → Y)
    (he : ∀ x : U, F x = (e x).val) {K : Set Y} (hK : IsCompact K) (hKV : K ⊆ V) :
    IsCompact (U ∩ F ⁻¹' K) := by
  have hKs : IsCompact ((Subtype.val : V → Y) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by
      simpa only [Subtype.range_val] using hKV)
  have h := hKs.image (continuous_subtype_val.comp e.symm.continuous)
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hFx⟩
    refine ⟨e ⟨x, hx⟩, ?_, ?_⟩
    · change (e ⟨x, hx⟩).val ∈ K
      rwa [← he ⟨x, hx⟩]
    · simp only [Function.comp_apply, e.symm_apply_apply]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(e.symm y).property, ?_⟩
    change F ((e.symm y) : X) ∈ K
    rw [he, e.apply_symm_apply]
    exact hy

/-- A cluster point of the actual interior map at a frontier point remains
on the target frontier, by properness of the interior homeomorphism. -/
theorem homeomorph_frontier_mapClusterPt_mem_frontier [LocallyCompactSpace Y]
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (F : X → Y)
    (he : ∀ x : U, F x = (e x).val) {a : X} (ha : a ∈ frontier U)
    {b : Y} (hc : MapClusterPt b (𝓝[U] a) F) : b ∈ frontier V := by
  have hFV : ∀ᶠ x in 𝓝[U] a, F x ∈ V := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hbcl : b ∈ closure V := hc.mem_closure_of_mem V (mem_map.mpr hFV)
  rw [hV.frontier_eq]
  refine ⟨hbcl, ?_⟩
  intro hbV
  obtain ⟨K, hKn, hKV, hK⟩ := local_compact_nhds (hV.mem_nhds hbV)
  have hpre := homeomorph_compact_preimage e F he hK hKV
  have han : a ∉ U ∩ F ⁻¹' K := by
    intro haK
    exact (hU.frontier_eq ▸ ha).2 haK.1
  have hneigh : (U ∩ F ⁻¹' K)ᶜ ∈ 𝓝 a := hpre.isClosed.isOpen_compl.mem_nhds han
  have hfreq := hc.frequently hKn
  have hev : ∀ᶠ x in 𝓝[U] a, x ∈ U ∧ x ∉ U ∩ F ⁻¹' K := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hneigh] with x hx hn
    exact ⟨hx, hn⟩
  obtain ⟨x, hxK, hxU, hn⟩ := (hfreq.and_eventually hev).exists
  exact hn ⟨hxU, hxK⟩

/-- An open target neighbourhood with compact frontier inside the target
interior captures the whole sufficiently small source interior neighbourhood. -/
theorem homeomorph_connected_approach_trapped
    (hU : IsOpen U) (e : U ≃ₜ V) (F : X → Y) (he : ∀ x : U, F x = (e x).val)
    (hlocal : ConnectedInteriorNeighborhoods U)
    (hcompact : IsCompact (closure V))
    {a : X} (ha : a ∈ frontier U) {b : Y}
    (hc : MapClusterPt b (𝓝[U] a) F)
    (O : Set Y) (hO : IsOpen O) (hbO : b ∈ O)
    (hfront : closure V ∩ frontier O ⊆ V) :
    ∃ W, IsOpen W ∧ a ∈ W ∧ F '' (W ∩ U) ⊆ O := by
  let K := closure V ∩ frontier O
  have hK : IsCompact K := hcompact.inter_right isClosed_frontier
  have hpre := homeomorph_compact_preimage e F he hK hfront
  have han : a ∉ U ∩ F ⁻¹' K := by
    intro haK
    exact (hU.frontier_eq ▸ ha).2 haK.1
  have hneigh := hpre.isClosed.isOpen_compl.mem_nhds han
  obtain ⟨W, hWa, hWsub, hWconn⟩ := hlocal a ha _ hneigh
  have hf : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr (fun x => (he x).symm)
  have himconn : IsPreconnected (F '' (W ∩ U)) := hWconn.image F (hf.mono inter_subset_right)
  have hfreq := hc.frequently (hO.mem_nhds hbO)
  have hev : ∀ᶠ x in 𝓝[U] a, x ∈ W ∩ U := inter_mem
    (mem_nhdsWithin_of_mem_nhds hWa) self_mem_nhdsWithin
  obtain ⟨x, hxO, hxW⟩ := (hfreq.and_eventually hev).exists
  have himsub : F '' (W ∩ U) ⊆ O := by
    apply himconn.subset_of_closure_inter_subset hO ⟨F x, ⟨x, hxW, rfl⟩, hxO⟩
    rintro y ⟨hyCl, x, hx, rfl⟩
    by_contra hn
    have hFxV : F x ∈ V := by rw [he ⟨x, hx.2⟩]; exact (e ⟨x, hx.2⟩).property
    exact hWsub hx.1 ⟨hx.2, subset_closure hFxV, hO.frontier_eq ▸ ⟨hyCl, hn⟩⟩
  obtain ⟨W', hW'W, hW'o, haW'⟩ := mem_nhds_iff.mp hWa
  exact ⟨W', hW'o, haW', (image_mono (inter_subset_inter_left U hW'W)).trans himsub⟩

/-- A finite partition by the actual compact connected frontier pieces. -/
structure CompactFrontierPartition {Z : Type*} [TopologicalSpace Z]
    (W : Set Z) (ι : Type*) where
  piece : ι → Set Z
  compact : ∀ i, IsCompact (piece i)
  connected : ∀ i, IsConnected (piece i)
  disjoint : Pairwise (fun i j => Disjoint (piece i) (piece j))
  cover : (⋃ i, piece i) = frontier W

namespace CompactFrontierPartition
variable {ι : Type*} (D : CompactFrontierPartition V ι)

omit [T2Space X] in
theorem piece_subset_frontier (i : ι) : D.piece i ⊆ frontier V := by
  rw [← D.cover]
  exact subset_iUnion D.piece i

omit [T2Space X] in
theorem index_eq_of_mem {i j : ι} {y : Y} (hi : y ∈ D.piece i) (hj : y ∈ D.piece j) : i = j := by
  by_contra hne
  exact disjoint_left.mp (D.disjoint hne) hi hj

omit [T2Space X] in
/-- A genuine open neighbourhood of one compact frontier component has
closure missing every other component, and its frontier inside the closed
region lies wholly in the actual interior. -/
theorem exists_separating_neighborhood [T2Space Y] [RegularSpace Y] [Finite ι]
    (hV : IsOpen V) (i : ι) :
    ∃ O : Set Y, IsOpen O ∧ D.piece i ⊆ O ∧
      closure O ∩ frontier V ⊆ D.piece i ∧ closure V ∩ frontier O ⊆ V := by
  let T := ⋃ j : {j : ι // j ≠ i}, D.piece j.val
  have hT : IsClosed T := isClosed_iUnion_of_finite (fun j => (D.compact j.val).isClosed)
  have hdis : D.piece i ⊆ Tᶜ := by
    intro y hy hyT
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyT
    exact disjoint_left.mp (D.disjoint j.property.symm) hy hj
  obtain ⟨O, hO, hDO, hOT⟩ := (D.compact i).exists_isOpen_closure_subset
    (hT.isOpen_compl.mem_nhdsSet.mpr hdis)
  have hcut : closure O ∩ frontier V ⊆ D.piece i := by
    rintro y ⟨hyO, hyV⟩
    rw [← D.cover] at hyV
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyV
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (hOT hyO (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)).elim
  refine ⟨O, hO, hDO, hcut, ?_⟩
  rintro y ⟨hyV, hyO⟩
  by_contra hn
  have hfront : y ∈ frontier V := hV.frontier_eq ▸ ⟨hyV, hn⟩
  have hD := hcut ⟨frontier_subset_closure hyO, hfront⟩
  exact (hO.frontier_eq ▸ hyO).2 (hDO hD)

end CompactFrontierPartition

/-- The genuine interior homeomorphism determines a locally constant label
on the source frontier, and every cluster point has that same target label. -/
theorem exists_locally_constant_frontier_map
    [T2Space Y] [LocallyCompactSpace Y] {ι : Type*} [Finite ι]
    (hU : IsOpen U) (hV : IsOpen V) (hcompact : IsCompact (closure V))
    (e : U ≃ₜ V) (F : X → Y) (he : ∀ x : U, F x = (e x).val)
    (hlocal : ConnectedInteriorNeighborhoods U) (D : CompactFrontierPartition V ι) :
    ∃ f : frontier U → ι, IsLocallyConstant f ∧
      ∀ (a : frontier U) (b : Y), MapClusterPt b (𝓝[U] a.val) F → b ∈ D.piece (f a) := by
  classical
  have hex (a : frontier U) : ∃ i : ι, ∃ b ∈ D.piece i, MapClusterPt b (𝓝[U] a.val) F := by
    have : NeBot (𝓝[U] a.val) := mem_closure_iff_nhdsWithin_neBot.mp a.property.1
    have hFV : ∀ᶠ x in 𝓝[U] a.val, F x ∈ closure V := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [he ⟨x, hx⟩]
      exact subset_closure (e ⟨x, hx⟩).property
    obtain ⟨b, _hb, hc⟩ := hcompact.exists_mapClusterPt
      (le_principal_iff.mpr (mem_map.mpr hFV))
    have hb := homeomorph_frontier_mapClusterPt_mem_frontier hU hV e F he a.property hc
    rw [← D.cover] at hb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    exact ⟨i, b, hi, hc⟩
  choose f b hb hc using hex
  have hstable (a : frontier U) : ∃ W : Set X, IsOpen W ∧ a.val ∈ W ∧
      ∀ (a' : frontier U), a'.val ∈ W → ∀ y : Y,
        MapClusterPt y (𝓝[U] a'.val) F → y ∈ D.piece (f a) := by
    obtain ⟨O, hO, hDO, hcut, hfront⟩ := D.exists_separating_neighborhood hV (f a)
    obtain ⟨W, hW, haW, htrap⟩ := homeomorph_connected_approach_trapped hU e F he hlocal
      hcompact a.property (hc a) O hO (hDO (hb a)) hfront
    refine ⟨W, hW, haW, ?_⟩
    intro a' ha' y hy
    have hWn := hW.mem_nhds ha'
    have hev : ∀ᶠ x in 𝓝[U] a'.val, F x ∈ O := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hWn, self_mem_nhdsWithin] with x hxW hxU
      exact htrap ⟨x, ⟨hxW, hxU⟩, rfl⟩
    exact hcut ⟨hy.mem_closure_of_mem O (mem_map.mpr hev),
      homeomorph_frontier_mapClusterPt_mem_frontier hU hV e F he a'.property hy⟩
  refine ⟨f, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro a
    obtain ⟨W, hW, haW, hstableW⟩ := hstable a
    have hWn : (Subtype.val : frontier U → X) ⁻¹' W ∈ 𝓝 a :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds haW)
    filter_upwards [hWn] with a' ha'
    exact D.index_eq_of_mem (hb a') (hstableW a' ha' (b a') (hc a'))
  · intro a y hy
    obtain ⟨W, _hW, haW, hstableW⟩ := hstable a
    exact hstableW a haW y hy

omit [T2Space X] in
/-- The actual graph-cluster relation is symmetric under the same interior
homeomorphism and its actual inverse. -/
theorem homeomorph_frontier_mapClusterPt_symm
    (e : U ≃ₜ V) (F : X → Y) (G : Y → X)
    (he : ∀ x : U, F x = (e x).val) (hG : ∀ y : V, G y = (e.symm y).val)
    {a : X} {b : Y} (hc : MapClusterPt b (𝓝[U] a) F) :
    MapClusterPt a (𝓝[V] b) G := by
  apply mapClusterPt_iff_frequently.mpr
  intro O hO
  rw [frequently_nhdsWithin_iff]
  change ∃ᶠ y in 𝓝 b, y ∈ {y | G y ∈ O ∧ y ∈ V}
  rw [← mem_closure_iff_frequently]
  apply mem_closure_iff_nhds.mpr
  intro W hW
  have hfreq := hc.frequently hW
  have hev : ∀ᶠ x in 𝓝[U] a, x ∈ O ∧ x ∈ U := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with x hx hxU
    exact ⟨hx, hxU⟩
  obtain ⟨x, hxW, hxO, hxU⟩ := (hfreq.and_eventually hev).exists
  have hFxV : F x ∈ V := by rw [he ⟨x, hxU⟩]; exact (e ⟨x, hxU⟩).property
  have hGF : G (F x) = x := by
    rw [he ⟨x, hxU⟩, hG (e ⟨x, hxU⟩), e.symm_apply_apply]
  exact ⟨F x, hxW, by simpa only [mem_ofPred_eq, hGF] using And.intro hxO hFxV⟩

omit [T2Space X] in
theorem homeomorph_frontier_cluster_exists
    (hcompact : IsCompact (closure V)) (e : U ≃ₜ V) (F : X → Y)
    (he : ∀ x : U, F x = (e x).val) (a : frontier U) :
    ∃ b : Y, MapClusterPt b (𝓝[U] a.val) F := by
  have : NeBot (𝓝[U] a.val) := mem_closure_iff_nhdsWithin_neBot.mp a.property.1
  have hev : ∀ᶠ x in 𝓝[U] a.val, F x ∈ closure V := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [he ⟨x, hx⟩]
    exact subset_closure (e ⟨x, hx⟩).property
  obtain ⟨b, _hb, hc⟩ := hcompact.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hev))
  exact ⟨b, hc⟩

omit [T2Space X] in
theorem CompactFrontierPartition.locallyConstant_eq_on_piece
    {ι Z : Type*} (D : CompactFrontierPartition V ι)
    (f : frontier V → Z) (hf : IsLocallyConstant f) (i : ι) (x y : D.piece i) :
    f ⟨x.val, D.piece_subset_frontier i x.property⟩ =
      f ⟨y.val, D.piece_subset_frontier i y.property⟩ := by
  let : PreconnectedSpace (D.piece i) :=
    isPreconnected_iff_preconnectedSpace.mp (D.connected i).2
  let inc : D.piece i → frontier V := fun z => ⟨z.val, D.piece_subset_frontier i z.property⟩
  exact (hf.comp_continuous (show Continuous inc by fun_prop)).apply_eq_of_preconnectedSpace x y

/-- The actual cluster relation of the graph of an interior homeomorphism.
No values of the map are chosen at frontier points. -/
def InteriorHomeomorphCluster (e : U ≃ₜ V) (a : X) (b : Y) : Prop :=
  ∀ O ∈ 𝓝 a, ∀ W ∈ 𝓝 b, ∃ x : U, x.val ∈ O ∧ (e x).val ∈ W

omit [T2Space X] in
theorem interiorHomeomorphCluster_iff_mapClusterPt
    (e : U ≃ₜ V) (F : X → Y) (he : ∀ x : U, F x = (e x).val) (a : X) (b : Y) :
    InteriorHomeomorphCluster e a b ↔ MapClusterPt b (𝓝[U] a) F := by
  constructor
  · intro hc
    apply mapClusterPt_iff_frequently.mpr
    intro W hW
    rw [frequently_nhdsWithin_iff]
    change ∃ᶠ x in 𝓝 a, x ∈ {x | F x ∈ W ∧ x ∈ U}
    rw [← mem_closure_iff_frequently]
    apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨x, hxO, hxW⟩ := hc O hO W hW
    exact ⟨x.val, hxO, he x ▸ hxW, x.property⟩
  · intro hc O hO W hW
    have hev : ∀ᶠ x in 𝓝[U] a, x ∈ O ∧ x ∈ U := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with x hx hxU
      exact ⟨hx, hxU⟩
    obtain ⟨x, hxW, hxO, hxU⟩ := ((hc.frequently hW).and_eventually hev).exists
    exact ⟨⟨x, hxU⟩, hxO, (he ⟨x, hxU⟩).symm ▸ hxW⟩

/-- Relatively compact interiors with cofinal connected approach neighbourhoods
have the same finite number of actual compact connected frontier pieces.
The equivalence is constructed from the cluster relation of the given
interior homeomorphism, in both directions, and retains that actual relation. -/
theorem frontier_partitions_equiv_with_cluster_correspondence
    [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    {ι κ : Type*} [Finite ι] [Finite κ]
    (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsCompact (closure U)) (hVc : IsCompact (closure V))
    (hUl : ConnectedInteriorNeighborhoods U) (hVl : ConnectedInteriorNeighborhoods V)
    (e : U ≃ₜ V) (hUne : U.Nonempty)
    (D : CompactFrontierPartition U ι) (E : CompactFrontierPartition V κ) :
    ∃ σ : ι ≃ κ, ∀ i a, a ∈ D.piece i → ∀ b,
      InteriorHomeomorphCluster e a b → b ∈ E.piece (σ i) := by
  classical
  obtain ⟨u, hu⟩ := hUne
  let F : X → Y := fun x => if hx : x ∈ U then (e ⟨x, hx⟩).val else (e ⟨u, hu⟩).val
  let G : Y → X := fun y => if hy : y ∈ V then (e.symm ⟨y, hy⟩).val else u
  have he (x : U) : F x = (e x).val := dite_eq_left x.property
  have hG (y : V) : G y = (e.symm y).val := dite_eq_left y.property
  obtain ⟨f, hf, hfmem⟩ := exists_locally_constant_frontier_map hU hV hVc e F he hUl E
  obtain ⟨g, hg, hgmem⟩ := exists_locally_constant_frontier_map hV hU hUc e.symm G hG hVl D
  choose a ha using fun i => (D.connected i).1
  choose b hb using fun j => (E.connected j).1
  let φ : ι → κ := fun i => f ⟨a i, D.piece_subset_frontier i (ha i)⟩
  let ψ : κ → ι := fun j => g ⟨b j, E.piece_subset_frontier j (hb j)⟩
  have hφ (i : ι) (x : frontier U) (hx : x.val ∈ D.piece i) : f x = φ i :=
    D.locallyConstant_eq_on_piece f hf i ⟨x.val, hx⟩ ⟨a i, ha i⟩
  have hψ (j : κ) (y : frontier V) (hy : y.val ∈ E.piece j) : g y = ψ j :=
    E.locallyConstant_eq_on_piece g hg j ⟨y.val, hy⟩ ⟨b j, hb j⟩
  refine ⟨⟨φ, ψ, ?_, ?_⟩, ?_⟩
  · intro i
    let x : frontier U := ⟨a i, D.piece_subset_frontier i (ha i)⟩
    obtain ⟨y, hxy⟩ := homeomorph_frontier_cluster_exists hVc e F he x
    have hy := homeomorph_frontier_mapClusterPt_mem_frontier hU hV e F he x.property hxy
    have hyE : y ∈ E.piece (φ i) := hfmem x y hxy
    have hyx := homeomorph_frontier_mapClusterPt_symm e F G he hG hxy
    have hxD := hgmem ⟨y, hy⟩ x.val hyx
    rw [hψ (φ i) ⟨y, hy⟩ hyE] at hxD
    exact D.index_eq_of_mem hxD (ha i)
  · intro j
    let y : frontier V := ⟨b j, E.piece_subset_frontier j (hb j)⟩
    obtain ⟨x, hyx⟩ := homeomorph_frontier_cluster_exists hUc e.symm G hG y
    have hx := homeomorph_frontier_mapClusterPt_mem_frontier hV hU e.symm G hG y.property hyx
    have hxD : x ∈ D.piece (ψ j) := hgmem y x hyx
    have hxy := homeomorph_frontier_mapClusterPt_symm e.symm G F hG he hyx
    have hyE := hfmem ⟨x, hx⟩ y.val hxy
    rw [hφ (ψ j) ⟨x, hx⟩ hxD] at hyE
    exact E.index_eq_of_mem hyE (hb j)
  · intro i a ha b hc
    let x : frontier U := ⟨a, D.piece_subset_frontier i ha⟩
    have hh := hfmem x b ((interiorHomeomorphCluster_iff_mapClusterPt e F he a b).mp hc)
    rw [hφ i x ha] at hh
    exact hh

/-- In particular the original frontier-component indices are equinumerous. -/
theorem frontier_partitions_equiv_of_homeomorph
    [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    {ι κ : Type*} [Finite ι] [Finite κ]
    (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsCompact (closure U)) (hVc : IsCompact (closure V))
    (hUl : ConnectedInteriorNeighborhoods U) (hVl : ConnectedInteriorNeighborhoods V)
    (e : U ≃ₜ V) (hUne : U.Nonempty)
    (D : CompactFrontierPartition U ι) (E : CompactFrontierPartition V κ) :
    Nonempty (ι ≃ κ) := by
  obtain ⟨σ, _⟩ := frontier_partitions_equiv_with_cluster_correspondence
    hU hV hUc hVc hUl hVl e hUne D E
  exact ⟨σ⟩

/-- A real target neighbourhood of an entire corresponding end captures a
whole ambient neighbourhood of the source frontier piece, on the unchanged
interior map. This gives actual neighbourhood control for peripheral loops. -/
theorem homeomorph_frontier_piece_neighborhood_image
    (hU : IsOpen U) (hcompact : IsCompact (closure V))
    (hlocal : ConnectedInteriorNeighborhoods U) (e : U ≃ₜ V) (hUne : U.Nonempty)
    (C : Set X) (hC : C ⊆ frontier U) (O : Set Y) (hO : IsOpen O)
    (hfront : closure V ∩ frontier O ⊆ V)
    (hlabel : ∀ a ∈ C, ∀ b, InteriorHomeomorphCluster e a b → b ∈ O) :
    ∃ W : Set X, IsOpen W ∧ C ⊆ W ∧ ∀ x : U, x.val ∈ W → (e x).val ∈ O := by
  classical
  obtain ⟨u, hu⟩ := hUne
  let F : X → Y := fun x => if hx : x ∈ U then (e ⟨x, hx⟩).val else (e ⟨u, hu⟩).val
  have he (x : U) : F x = (e x).val := dite_eq_left x.property
  have hex (a : C) : ∃ W : Set X, IsOpen W ∧ a.val ∈ W ∧ F '' (W ∩ U) ⊆ O := by
    obtain ⟨b, hc⟩ := homeomorph_frontier_cluster_exists hcompact e F he ⟨a.val, hC a.property⟩
    have hbO := hlabel a.val a.property b
      ((interiorHomeomorphCluster_iff_mapClusterPt e F he a.val b).mpr hc)
    exact homeomorph_connected_approach_trapped hU e F he hlocal hcompact (hC a.property)
      hc O hO hbO hfront
  choose W hW haW htrap using hex
  refine ⟨⋃ a : C, W a, isOpen_iUnion hW, ?_, ?_⟩
  · intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, haW ⟨a, ha⟩⟩
  · intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    rw [← he]
    exact htrap a ⟨x.val, ⟨ha, x.property⟩, rfl⟩

end LowDimensionalTopology.Geometry.Auxiliary.Topology
