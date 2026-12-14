module
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Finite-speed continuation through a covering of a complete metric base

A fixed local Lipschitz bound globalizes by actual interval subdivision.
A relative local isometry therefore has Cauchy projections at finite endpoints.
The actual evenly covered neighbourhood and connected tails force one sheet,
giving a genuine endpoint of the lift without a global-development hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- A fixed local speed bound controls the two endpoints of a metric curve.
The proof subdivides the actual interval through its genuine neighbourhood cover. -/
theorem dist_endpoints_le_of_locally_lipschitz
    {M : Type*} [PseudoMetricSpace M] (f : I → M) (K : ℝ)
    (hlocal : ∀ t : I, ∃ W ∈ 𝓝 t, ∀ u ∈ W, ∀ v ∈ W,
      dist (f u) (f v) ≤ K * dist u v) : dist (f 0) (f 1) ≤ K := by
  choose W hW hbound using hlocal
  choose V hVW hVo htV using fun t => mem_nhds_iff.mp (hW t)
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hVo (by
      intro x _
      exact mem_iUnion.mpr ⟨x, htV x⟩)
  have hstep (n : ℕ) : dist (f (t n)) (f (t (n + 1))) ≤ K * ((t (n + 1) : ℝ) - t n) := by
    obtain ⟨i, hi⟩ := hcover n
    have hle : t n ≤ t (n + 1) := hmono (Nat.le_succ n)
    have hleR : (t n : ℝ) ≤ t (n + 1) := hle
    have hb := hbound i (t n) (hVW i (hi ⟨le_rfl, hle⟩))
      (t (n + 1)) (hVW i (hi ⟨hle, le_rfl⟩))
    simpa only [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleR), neg_sub] using hb
  have hsum (n : ℕ) : dist (f 0) (f (t n)) ≤ K * (t n : ℝ) := by
    induction n with
    | zero => simp [ht0]
    | succ n ih =>
      calc
        dist (f 0) (f (t (n + 1))) ≤ dist (f 0) (f (t n)) + dist (f (t n)) (f (t (n + 1))) :=
          dist_triangle _ _ _
        _ ≤ K * (t n : ℝ) + K * ((t (n + 1) : ℝ) - t n) := add_le_add ih (hstep n)
        _ = K * (t (n + 1) : ℝ) := by ring
  simpa [hN N le_rfl] using hsum N

/-- On a convex real interval, a fixed Lipschitz constant valid locally is valid globally. -/
theorem lipschitzWith_of_locally_lipschitz_on_convex
    {M : Type*} [PseudoMetricSpace M] {s : Set ℝ} (hs : Convex ℝ s)
    (f : s → M) (K : NNReal)
    (hlocal : ∀ x : s, ∃ W ∈ 𝓝 x, ∀ u ∈ W, ∀ v ∈ W,
      dist (f u) (f v) ≤ K * dist u v) : LipschitzWith K f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  let γ : I → s := fun t => ⟨AffineMap.lineMap x.val y.val t.val,
    hs.lineMap_mem x.property y.property t.property⟩
  have hγ : Continuous γ := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    fun_prop
  have hγ0 : γ 0 = x := by apply Subtype.ext; simp [γ]
  have hγ1 : γ 1 = y := by apply Subtype.ext; simp [γ]
  have hγdist (u v : I) : dist (γ u) (γ v) = dist x y * dist u v := by
    simp only [γ, Subtype.dist_eq, Real.dist_eq, AffineMap.lineMap_apply_module, smul_eq_mul]
    have heq : (1 - u.val) * x.val + u.val * y.val -
        ((1 - v.val) * x.val + v.val * y.val) = (y.val - x.val) * (u.val - v.val) := by ring
    rw [heq, abs_mul, abs_sub_comm y.val x.val]
  have hl (t : I) : ∃ W ∈ 𝓝 t, ∀ u ∈ W, ∀ v ∈ W,
      dist (f (γ u)) (f (γ v)) ≤ (K * dist x y) * dist u v := by
    obtain ⟨W, hW, hbound⟩ := hlocal (γ t)
    refine ⟨γ ⁻¹' W, hγ.continuousAt.preimage_mem_nhds hW, ?_⟩
    intro u hu v hv
    calc
      dist (f (γ u)) (f (γ v)) ≤ K * dist (γ u) (γ v) := hbound _ hu _ hv
      _ = _ := by rw [hγdist]; ring
  have h := dist_endpoints_le_of_locally_lipschitz (f ∘ γ) (K * dist x y) hl
  simpa only [Function.comp_apply, hγ0, hγ1] using h

/-- A finite-speed partial lift through a relative local isometry has the same
speed bound after projection to the original metric base. -/
theorem relative_local_isometry_projected_lipschitz
    {C B H : Type*} [TopologicalSpace C] [PseudoMetricSpace B] [PseudoMetricSpace H]
    (p : C → B) (d : C → H)
    (hmetric : ∀ z : C, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (p u) (p v) = dist (d u) (d v))
    {s : Set ℝ} (hs : Convex ℝ s) (Γ : s → C) (hΓ : Continuous Γ) (K : NNReal)
    (hspeed : LipschitzWith K (d ∘ Γ)) : LipschitzWith K (p ∘ Γ) := by
  apply lipschitzWith_of_locally_lipschitz_on_convex hs _ K
  intro t
  obtain ⟨W, hW, hdist⟩ := hmetric (Γ t)
  refine ⟨Γ ⁻¹' W, hΓ.continuousAt.preimage_mem_nhds hW, ?_⟩
  intro u hu v hv
  change dist (p (Γ u)) (p (Γ v)) ≤ _
  rw [hdist (Γ u) hu (Γ v) hv]
  exact hspeed.dist_le_mul u v

/-- Completeness of the original base supplies a limit for the projection of
any finite-speed partial lift approaching a finite parameter endpoint. -/
theorem relative_local_isometry_projected_limit
    {C B H : Type*} [TopologicalSpace C] [MetricSpace B] [CompleteSpace B] [PseudoMetricSpace H]
    (p : C → B) (d : C → H)
    (hmetric : ∀ z : C, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (p u) (p v) = dist (d u) (d v))
    {s : Set ℝ} (hs : Convex ℝ s) (Γ : s → C) (hΓ : Continuous Γ) (K : NNReal)
    (hspeed : LipschitzWith K (d ∘ Γ)) (l : Filter s) [l.NeBot] (b : ℝ)
    (hend : Tendsto (Subtype.val : s → ℝ) l (𝓝 b)) :
    ∃ x : B, Tendsto (p ∘ Γ) l (𝓝 x) := by
  have hc : Cauchy l := (cauchy_comap_uniformSpace (f := (Subtype.val : s → ℝ))).mpr hend.cauchy_map
  have hp := relative_local_isometry_projected_lipschitz p d hmetric hs Γ hΓ K hspeed
  exact cauchy_map_iff_exists_tendsto.mp (hc.map hp.uniformContinuous)

/-- A continuous lift through a genuine covering acquires an endpoint whenever
its projection has a limit and the source filter has connected tails. -/
theorem covering_lift_tendsto_of_connected_tails
    {C B D : Type*} [TopologicalSpace C] [TopologicalSpace B] [TopologicalSpace D]
    {p : C → B} (hp : IsCoveringMap p) (Γ : D → C) (hΓ : Continuous Γ)
    (l : Filter D) [l.NeBot]
    (hconn : ∀ W ∈ l, ∃ V ∈ l, IsPreconnected V ∧ V ⊆ W)
    (b : B) (hlim : Tendsto (p ∘ Γ) l (𝓝 b)) :
    ∃ c : C, p c = b ∧ Tendsto Γ l (𝓝 c) := by
  obtain ⟨U, hbU, hU, -, H, hH⟩ := (hp b).2
  let := (hp b).1
  obtain ⟨V, hVl, hVc, hVsub⟩ := hconn ((p ∘ Γ) ⁻¹' U) (hlim (hU.mem_nhds hbU))
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hVc
  obtain ⟨t₀, ht₀⟩ := Filter.Eventually.exists hVl
  let ΓV : V → p ⁻¹' U := fun t => ⟨Γ t.val, hVsub t.property⟩
  have hΓV : Continuous ΓV := (hΓ.comp continuous_subtype_val).subtype_mk _
  let k := (H (ΓV ⟨t₀, ht₀⟩)).2
  have hlabel (t : V) : (H (ΓV t)).2 = k :=
    ((IsLocallyConstant.iff_continuous _).mpr (H.continuous.comp hΓV).snd).apply_eq_of_preconnectedSpace _ _
  let c : C := (H.symm (⟨b, hbU⟩, k)).val
  have hpc : p c = b := by
    have hh := hH (H.symm (⟨b, hbU⟩, k))
    simpa only [H.apply_symm_apply] using hh.symm
  have heval (t : V) : Γ t.val = (H.symm (⟨p (Γ t.val), hVsub t.property⟩, k)).val := by
    have hpair : H (ΓV t) = (⟨p (Γ t.val), hVsub t.property⟩, k) :=
      Prod.ext (Subtype.ext (hH (ΓV t))) (hlabel t)
    have hh := congrArg (Subtype.val : p ⁻¹' U → C) (H.symm_apply_apply (ΓV t))
    rw [hpair] at hh
    exact hh.symm
  let L := Filter.comap (Subtype.val : V → D) l
  have hβ : Tendsto (fun t : V => (⟨p (Γ t.val), hVsub t.property⟩ : U)) L (𝓝 ⟨b, hbU⟩) :=
    tendsto_subtype_rng.mpr (hlim.comp tendsto_comap)
  have hproj := (continuous_subtype_val.comp H.symm.continuous).continuousAt.tendsto.comp
    (hβ.prodMk_nhds (tendsto_const_nhds (x := k)))
  have hΓlim : Tendsto (Γ ∘ (Subtype.val : V → D)) L (𝓝 c) :=
    hproj.congr' (Filter.Eventually.of_forall fun t => (heval t).symm)
  have hmap : Filter.map (Subtype.val : V → D) L = l :=
    Filter.map_comap_of_mem (by simpa only [Subtype.range_val] using hVl)
  refine ⟨c, hpc, ?_⟩
  rw [← hmap]
  exact tendsto_map'_iff.mpr hΓlim

theorem real_open_interval_atTop_connected_tails (a b : ℝ) (hab : a < b) :
    ∀ W ∈ (atTop : Filter (Ioo a b)), ∃ V ∈ (atTop : Filter (Ioo a b)),
      IsPreconnected V ∧ V ⊆ W := by
  let : Nonempty (Ioo a b) := (nonempty_Ioo.mpr hab).to_subtype
  intro W hW
  obtain ⟨x, hx⟩ := Filter.mem_atTop_sets.mp hW
  refine ⟨Ici x, Filter.eventually_ge_atTop x, ?_, hx⟩
  have himage : (Subtype.val : Ioo a b → ℝ) '' Ici x = Ico x.val b := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u.property.2⟩
    · intro ht
      exact ⟨⟨t, x.property.1.trans_le ht.1, ht.2⟩, ht.1, rfl⟩
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [himage]
  exact isPreconnected_Ico

/-- A genuine finite-speed partial development through a covering of a complete
base cannot escape at a finite endpoint. Both the source point and its true
developed endpoint are obtained, without assuming global development. -/
theorem relative_local_isometry_lift_endpoint
    {C B H : Type*} [TopologicalSpace C] [MetricSpace B] [CompleteSpace B] [MetricSpace H]
    {p : C → B} (hp : IsCoveringMap p) (d : C → H) (hd : Continuous d)
    (hmetric : ∀ z : C, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (p u) (p v) = dist (d u) (d v))
    {a b : ℝ} (hab : a < b) (Γ : Ioo a b → C) (hΓ : Continuous Γ) (K : NNReal)
    (hspeed : LipschitzWith K (d ∘ Γ)) (γ : ℝ → H) (hγ : ContinuousAt γ b)
    (hdev : ∀ t : Ioo a b, d (Γ t) = γ t.val) :
    ∃ c : C, d c = γ b ∧ Tendsto Γ atTop (𝓝 c) := by
  let : Nonempty (Ioo a b) := (nonempty_Ioo.mpr hab).to_subtype
  have hend : Tendsto (Subtype.val : Ioo a b → ℝ) atTop (𝓝 b) := by
    change Filter.map (Subtype.val : Ioo a b → ℝ) atTop ≤ 𝓝 b
    rw [map_coe_Ioo_atTop hab]
    exact nhdsWithin_le_nhds
  obtain ⟨x, hx⟩ := relative_local_isometry_projected_limit p d hmetric (convex_Ioo a b)
    Γ hΓ K hspeed atTop b hend
  obtain ⟨c, -, hc⟩ := covering_lift_tendsto_of_connected_tails hp Γ hΓ atTop
    (real_open_interval_atTop_connected_tails a b hab) x hx
  have htarget : Tendsto (d ∘ Γ) atTop (𝓝 (γ b)) :=
    (hγ.tendsto.comp hend).congr' (Filter.Eventually.of_forall fun t => (hdev t).symm)
  exact ⟨c, tendsto_nhds_unique (hd.continuousAt.tendsto.comp hc) htarget, hc⟩

end LowDimensionalTopology.Geometry.Auxiliary.Topology
