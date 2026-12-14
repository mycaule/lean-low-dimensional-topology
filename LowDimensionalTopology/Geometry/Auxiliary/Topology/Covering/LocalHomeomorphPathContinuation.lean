module
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.RelativeIsometryContinuation
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Order.LeftRight

/-!
# Full finite-speed path lifting from actual complete-base continuation

Normalized local interval lifts agree by local injectivity and separation.
Their genuine maximal union is open and convex. A finite right supremum acquires
an actual endpoint through the complete-base theorem, and the local inverse
extends it further. Thus Lipschitz real curves lift for the whole unit interval.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

variable {C H : Type*} [TopologicalSpace C] [TopologicalSpace H]

/-- A normalized genuine lift on an open real interval. -/
structure OpenIntervalCurveLift (d : C → H) (γ : ℝ → H) (c₀ : C) where
  source : Set ℝ
  isOpen_source : IsOpen source
  convex_source : Convex ℝ source
  zero_mem : 0 ∈ source
  toFun : ℝ → C
  continuousOn_toFun : ContinuousOn toFun source
  develops : ∀ t ∈ source, d (toFun t) = γ t
  at_zero : toFun 0 = c₀

theorem openIntervalCurveLift_nonempty (d : C → H) (hd : IsLocalHomeomorph d)
    (γ : ℝ → H) (hγ : Continuous γ) (c₀ : C) (h₀ : d c₀ = γ 0) :
    Nonempty (OpenIntervalCurveLift d γ c₀) := by
  obtain ⟨e, he, hde⟩ := hd c₀
  have htarget : γ 0 ∈ e.target := h₀ ▸ hde ▸ e.map_source he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hγ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget))
  refine ⟨⟨Metric.ball 0 r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr,
    e.symm ∘ γ, e.continuousOn_invFun.comp hγ.continuousOn hball, ?_, ?_⟩⟩
  · intro t ht
    change d (e.symm (γ t)) = γ t
    rw [hde]
    exact e.right_inv (hball ht)
  · change e.symm (γ 0) = c₀
    rw [← h₀, hde]
    exact e.left_inv he

theorem OpenIntervalCurveLift.agree [T2Space C] {d : C → H} (hd : IsLocalHomeomorph d)
    {γ : ℝ → H} {c₀ : C} (L M : OpenIntervalCurveLift d γ c₀) :
    EqOn L.toFun M.toFun (L.source ∩ M.source) := by
  apply (T2Space.isSeparatedMap d).eqOn_of_comp_eqOn hd.isLocallyInjective
    (L.convex_source.inter M.convex_source).isPreconnected
    (L.continuousOn_toFun.mono inter_subset_left) (M.continuousOn_toFun.mono inter_subset_right)
  · intro t ht
    exact (L.develops t ht.1).trans (M.develops t ht.2).symm
  · exact ⟨L.zero_mem, M.zero_mem⟩
  · exact L.at_zero.trans M.at_zero.symm

def maximalCurveLiftSource (d : C → H) (γ : ℝ → H) (c₀ : C) : Set ℝ :=
  {t | ∃ L : OpenIntervalCurveLift d γ c₀, t ∈ L.source}

def maximalCurveLift (d : C → H) (γ : ℝ → H) (c₀ : C) (t : ℝ) : C := by
  classical
  exact if ht : t ∈ maximalCurveLiftSource d γ c₀ then ht.choose.toFun t else c₀

theorem maximalCurveLift_eq [T2Space C] {d : C → H} (hd : IsLocalHomeomorph d)
    {γ : ℝ → H} {c₀ : C} (L : OpenIntervalCurveLift d γ c₀) {t : ℝ} (ht : t ∈ L.source) :
    maximalCurveLift d γ c₀ t = L.toFun t := by
  have hm : t ∈ maximalCurveLiftSource d γ c₀ := ⟨L, ht⟩
  rw [maximalCurveLift, dite_eq_left hm]
  exact hm.choose.agree hd L ⟨hm.choose_spec, ht⟩

omit [TopologicalSpace H] in
theorem maximalCurveLiftSource_isOpen (d : C → H) (γ : ℝ → H) (c₀ : C) :
    IsOpen (maximalCurveLiftSource d γ c₀) := by
  have heq : maximalCurveLiftSource d γ c₀ = ⋃ L : OpenIntervalCurveLift d γ c₀, L.source := by
    ext t
    simp only [maximalCurveLiftSource, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  exact isOpen_iUnion fun L => L.isOpen_source

theorem maximalCurveLift_continuousOn [T2Space C] {d : C → H} (hd : IsLocalHomeomorph d)
    (γ : ℝ → H) (c₀ : C) :
    ContinuousOn (maximalCurveLift d γ c₀) (maximalCurveLiftSource d γ c₀) := by
  intro t ht
  obtain ⟨L, htL⟩ := ht
  apply ContinuousAt.continuousWithinAt
  apply (L.continuousOn_toFun.continuousAt (L.isOpen_source.mem_nhds htL)).congr_of_eventuallyEq
  filter_upwards [L.isOpen_source.mem_nhds htL] with u hu
  exact maximalCurveLift_eq hd L hu

omit [TopologicalSpace H] in
theorem maximalCurveLiftSource_convex (d : C → H) (γ : ℝ → H) (c₀ : C)
    (hL : Nonempty (OpenIntervalCurveLift d γ c₀)) : Convex ℝ (maximalCurveLiftSource d γ c₀) := by
  obtain ⟨L₀⟩ := hL
  have hzero : 0 ∈ maximalCurveLiftSource d γ c₀ := ⟨L₀, L₀.zero_mem⟩
  have hstar : StarConvex ℝ 0 (maximalCurveLiftSource d γ c₀) := by
    intro y hy a b ha hb hab
    obtain ⟨L, hyL⟩ := hy
    exact ⟨L, L.convex_source L.zero_mem hyL ha hb hab⟩
  exact ((starConvex_iff_ordConnected hzero).mp hstar).convex

theorem maximalCurveLift_develops [T2Space C] {d : C → H} (hd : IsLocalHomeomorph d)
    (γ : ℝ → H) (c₀ : C) {t : ℝ} (ht : t ∈ maximalCurveLiftSource d γ c₀) :
    d (maximalCurveLift d γ c₀ t) = γ t := by
  obtain ⟨L, htL⟩ := ht
  rw [maximalCurveLift_eq hd L htL]
  exact L.develops t htL

theorem maximalCurveLift_at_zero [T2Space C] {d : C → H} (hd : IsLocalHomeomorph d)
    (γ : ℝ → H) (c₀ : C) (hL : Nonempty (OpenIntervalCurveLift d γ c₀)) :
    maximalCurveLift d γ c₀ 0 = c₀ := by
  obtain ⟨L⟩ := hL
  rw [maximalCurveLift_eq hd L L.zero_mem]
  exact L.at_zero

/-- An endpoint of a normalized partial lift extends the lift through that endpoint. -/
theorem openIntervalCurveLift_extend_right [T2Space C] {d : C → H} (hd : IsLocalHomeomorph d)
    (γ : ℝ → H) (hγ : Continuous γ) (c₀ : C) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hL : Nonempty (OpenIntervalCurveLift d γ c₀))
    (hsub : Ioo a b ⊆ maximalCurveLiftSource d γ c₀)
    (c : C) (hc : d c = γ b)
    (hlim : Tendsto (fun t : Ioo a b => maximalCurveLift d γ c₀ t.val) atTop (𝓝 c)) :
    ∃ L : OpenIntervalCurveLift d γ c₀, ∃ t > b, t ∈ L.source := by
  classical
  let F := maximalCurveLift d γ c₀
  obtain ⟨e, hce, hde⟩ := hd c
  have hgb : γ b ∈ e.target := by rw [← hc, hde]; exact e.map_source hce
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hγ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hgb))
  let g := e.symm ∘ γ
  have hgbc : g b = c := by
    change e.symm (γ b) = c
    rw [← hc, hde]
    exact e.left_inv hce
  let V := Ioo a (b + r)
  let P := (Iio b).piecewise F g
  have hPb : P b = g b := piecewise_eq_of_notMem (Iio b) F g (not_lt.mpr le_rfl)
  have hP : ContinuousOn P V := by
    apply ContinuousOn.piecewise'
    · intro t ht
      have htb : t = b := by simpa only [frontier_Iio, mem_singleton_iff] using ht.2
      subst t
      have hleft : Tendsto F (𝓝[<] b) (𝓝 c) :=
        (tendsto_comp_coe_Ioo_atTop (ha.trans hb)).mp hlim
      change Tendsto F (𝓝[V ∩ Iio b] b) (𝓝 (P b))
      rw [hPb, hgbc]
      exact hleft.mono_left (nhdsWithin_mono _ inter_subset_right)
    · intro t ht
      have htb : t = b := by simpa only [frontier_Iio, mem_singleton_iff] using ht.2
      subst t
      change Tendsto g (𝓝[V ∩ (Iio b)ᶜ] b) (𝓝 (P b))
      rw [hPb]
      exact ((e.continuousAt_symm hgb).comp hγ.continuousAt).continuousWithinAt
    · exact (maximalCurveLift_continuousOn hd γ c₀).mono (fun t ht => hsub ⟨ht.1.1, ht.2⟩)
    · apply e.continuousOn_invFun.comp hγ.continuousOn
      intro t ht
      apply hball
      change dist t b < r
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp ht.2))]
      linarith [ht.1.2]
  have hPdev : ∀ t ∈ V, d (P t) = γ t := by
    intro t ht
    by_cases htb : t < b
    · rw [show P t = F t from piecewise_eq_of_mem (Iio b) F g htb]
      exact maximalCurveLift_develops hd γ c₀ (hsub ⟨ht.1, htb⟩)
    · rw [show P t = g t from piecewise_eq_of_notMem (Iio b) F g htb, hde]
      apply e.right_inv
      apply hball
      change dist t b < r
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt htb))]
      linarith [ht.2]
  have hPzero : P 0 = c₀ := by
    rw [show P 0 = F 0 from piecewise_eq_of_mem (Iio b) F g hb]
    exact maximalCurveLift_at_zero hd γ c₀ hL
  let L : OpenIntervalCurveLift d γ c₀ :=
    ⟨V, isOpen_Ioo, convex_Ioo _ _, ⟨ha, by linarith⟩, P, hP, hPdev, hPzero⟩
  refine ⟨L, b + r / 2, by linarith, ?_⟩
  exact ⟨by linarith, by linarith⟩

/-- A relative local isometry over a genuine covering of a complete base lifts
every globally Lipschitz real curve for the full unit interval. The maximal
interval is assembled from actual compatible local lifts, and a finite supremum
would contradict the proved endpoint continuation. -/
theorem relative_local_isometry_lift_lipschitz_curve [T2Space C]
    {B N : Type*} [MetricSpace B] [CompleteSpace B] [MetricSpace N]
    {p : C → B} (hp : IsCoveringMap p) (d : C → N) (hd : IsLocalHomeomorph d)
    (hmetric : ∀ z : C, ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (p u) (p v) = dist (d u) (d v))
    (γ : ℝ → N) (K : NNReal) (hspeed : LipschitzWith K γ)
    (c₀ : C) (h₀ : d c₀ = γ 0) :
    ∃ Γ : C(I, C), d ∘ Γ = (fun t : I => γ t.val) ∧ Γ 0 = c₀ := by
  let V := maximalCurveLiftSource d γ c₀
  let F := maximalCurveLift d γ c₀
  have hL := openIntervalCurveLift_nonempty d hd γ hspeed.continuous c₀ h₀
  obtain ⟨L₀⟩ := hL
  have hzero : 0 ∈ V := ⟨L₀, L₀.zero_mem⟩
  have hVo : IsOpen V := maximalCurveLiftSource_isOpen d γ c₀
  have hconv : Convex ℝ V := maximalCurveLiftSource_convex d γ c₀ ⟨L₀⟩
  have hF : ContinuousOn F V := maximalCurveLift_continuousOn hd γ c₀
  have hdev (t : ℝ) (ht : t ∈ V) : d (F t) = γ t := maximalCurveLift_develops hd γ c₀ ht
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ∈ V := by
    intro t ht
    by_contra htV
    have hbdd : BddAbove V := by
      refine ⟨t, ?_⟩
      intro x hx
      by_contra hxt
      exact htV (hconv.ordConnected.out hzero hx ⟨ht, le_of_lt (lt_of_not_ge hxt)⟩)
    let b := sSup V
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hzero)
    have hplus : r / 2 ∈ V := hball (by
      change |r / 2 - 0| < r
      rw [sub_zero, abs_of_pos (by linarith : 0 < r / 2)]
      linarith)
    have hb : 0 < b := lt_of_lt_of_le (by linarith : 0 < r / 2) (le_csSup hbdd hplus)
    let a := -r / 2
    have ha : a < 0 := by dsimp [a]; linarith
    have haV : a ∈ V := hball (by
      change |-r / 2 - 0| < r
      rw [sub_zero, abs_of_neg (by linarith : -r / 2 < 0)]
      linarith)
    have hsub : Ioo a b ⊆ V := by
      intro x hx
      obtain ⟨y, hyV, hxy⟩ := (lt_csSup_iff hbdd ⟨0, hzero⟩).mp hx.2
      exact hconv.ordConnected.out haV hyV ⟨hx.1.le, hxy.le⟩
    let f : Ioo a b → C := fun u => F u.val
    have hf : Continuous f := hF.comp_continuous continuous_subtype_val (fun u => hsub u.property)
    have hfspeed : LipschitzWith K (d ∘ f) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      change dist (d (F u.val)) (d (F v.val)) ≤ _
      rw [hdev u.val (hsub u.property), hdev v.val (hsub v.property)]
      exact hspeed.dist_le_mul u.val v.val
    obtain ⟨c, hc, hlim⟩ := relative_local_isometry_lift_endpoint hp d hd.continuous hmetric
      (ha.trans hb) f hf K hfspeed γ hspeed.continuous.continuousAt
      (fun u => hdev u.val (hsub u.property))
    obtain ⟨L, u, hbu, hu⟩ := openIntervalCurveLift_extend_right hd γ hspeed.continuous c₀
      ha hb ⟨L₀⟩ hsub c hc hlim
    exact (not_lt_of_ge (le_csSup hbdd (show u ∈ V from ⟨L, hu⟩))) hbu
  have hcont : Continuous (fun t : I => F t.val) :=
    hF.comp_continuous continuous_subtype_val (fun t => hnonneg t.val t.property.1)
  refine ⟨⟨fun t => F t.val, hcont⟩, ?_, ?_⟩
  · funext t
    exact hdev t.val (hnonneg t.val t.property.1)
  · exact maximalCurveLift_at_zero hd γ c₀ ⟨L₀⟩

end LowDimensionalTopology.Geometry.Auxiliary.Topology
