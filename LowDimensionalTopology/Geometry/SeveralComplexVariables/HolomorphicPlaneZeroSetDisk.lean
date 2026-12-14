/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.SeveralComplexVariables.HolomorphicParameterZeroPersistence
public import LowDimensionalTopology.Geometry.SeveralComplexVariables.HolomorphicTransverseDerivatives
public import LowDimensionalTopology.Geometry.SeveralComplexVariables.ScalarPartialAnalyticChart
public import Mathlib.Tactic.Order

/-!
# A holomorphic disk in a scalar zero set in two complex coordinates

Choose a zero with least finite transverse order. The preceding transverse
derivative has a genuine analytic implicit chart and vanishes at every zero
of the original function. Persistence of the original zeros identifies its
graph with original zeros. A locally zero transverse slice supplies the
disk directly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.SeveralComplexVariables

private theorem planeDisk_of_locallyZeroSlice
    {U : Set ((Fin 1 → ℂ) × ℂ)} (hU : IsOpen U)
    {f : ((Fin 1 → ℂ) × ℂ) → ℂ} {p : (Fin 1 → ℂ) × ℂ} (hp : p ∈ U)
    (hzero : ∀ᶠ z in 𝓝 p.2, f (p.1, z) = 0) :
    ∃ γ : ℂ → ((Fin 1 → ℂ) × ℂ),
      AnalyticOnNhd ℂ γ (ball (0 : ℂ) 1) ∧ InjOn γ (ball (0 : ℂ) 1) ∧
      MapsTo γ (ball (0 : ℂ) 1) {q | q ∈ U ∧ f q = 0} := by
  have hnear : ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ U :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hU.mem_nhds hp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hnear.and hzero)
  let γ : ℂ → ((Fin 1 → ℂ) × ℂ) := fun z => (p.1, p.2 + (r : ℂ) * z)
  have hscale {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      dist (p.2 + (r : ℂ) * z) p.2 < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro z _hz
    exact analyticAt_const.prod (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  · intro z _hz w _hw h
    have hs : p.2 + (r : ℂ) * z = p.2 + (r : ℂ) * w := congrArg Prod.snd h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel hs)
  · intro z hz
    exact hball (hscale hz)

/-- Every nonempty scalar analytic zero set on an open domain in two
complex coordinates contains an actual injective analytic unit disk. -/
theorem holomorphic_plane_zero_set_contains_disk
    {U : Set ((Fin 1 → ℂ) × ℂ)} (hU : IsOpen U)
    {f : ((Fin 1 → ℂ) × ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hzero : ∃ p ∈ U, f p = 0) :
    ∃ γ : ℂ → ((Fin 1 → ℂ) × ℂ),
      AnalyticOnNhd ℂ γ (ball (0 : ℂ) 1) ∧ InjOn γ (ball (0 : ℂ) 1) ∧
      MapsTo γ (ball (0 : ℂ) 1) {q | q ∈ U ∧ f q = 0} := by
  classical
  obtain ⟨p, hp, hfp⟩ := hzero
  by_cases hpzero : ∀ᶠ z in 𝓝 p.2, f (p.1, z) = 0
  · exact planeDisk_of_locallyZeroSlice hU hp hpzero
  obtain ⟨j, hj⟩ := exists_scalarTransverseDeriv_ne_zero hU hf hp hpzero
  have hex : ∃ j : ℕ, ∃ q ∈ U, f q = 0 ∧ scalarTransverseDeriv f j q ≠ 0 :=
    ⟨j, p, hp, hfp, hj⟩
  let m : ℕ := Nat.find hex
  obtain ⟨q, hq, hfq, hmq⟩ :
      ∃ q ∈ U, f q = 0 ∧ scalarTransverseDeriv f m q ≠ 0 := Nat.find_spec hex
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hmzero
    apply hmq
    simpa only [hmzero, scalarTransverseDeriv] using hfq
  let k : ℕ := m - 1
  have hkm : k + 1 = m := by dsimp [k]; omega
  let h := scalarTransverseDeriv f k
  have hh : AnalyticOnNhd ℂ h U := analyticOnNhd_scalarTransverseDeriv hf k
  have hzeros : ∀ z ∈ U, f z = 0 → h z = 0 := by
    intro z hz hfz
    by_contra hhz
    have hle : m ≤ k := Nat.find_min' hex ⟨z, hz, hfz, hhz⟩
    dsimp [k] at hle
    omega
  have hpartial : (fderiv ℂ h q) (0, 1) ≠ 0 := by
    change scalarTransverseDeriv f (k + 1) q ≠ 0
    rw [hkm]
    exact hmq
  obtain ⟨e, heFun, heMem, heSource, heInv, heCoords⟩ :=
    exists_scalar_partial_analytic_chart hU hq hh hpartial
  have hePoint : e q = (0, q.1) := by
    rw [heFun]
    exact Prod.ext (hzeros q hq hfq) rfl
  have hslice : AnalyticAt ℂ (fun z : ℂ => f (q.1, z)) q.2 :=
    (hf q hq).comp (analyticAt_const.prod analyticAt_id)
  have hsliceNonzero : ¬∀ᶠ z in 𝓝 q.2, f (q.1, z) = 0 := by
    intro hloc
    have heq : (fun z : ℂ => f (q.1, z)) =ᶠ[𝓝 q.2] (0 : ℂ → ℂ) := hloc
    have hd := Filter.EventuallyEq.iteratedDeriv_eq m heq
    apply hmq
    rw [scalarTransverseDeriv_eq_iteratedDeriv hU hf m hq]
    simpa only [iteratedDeriv_const_zero] using hd
  have hisolated := hslice.eventually_eq_zero_or_eventually_ne_zero.resolve_left hsliceNonzero
  rw [eventually_nhdsWithin_iff] at hisolated
  have hsourceSlice : ∀ᶠ z in 𝓝 q.2, (q.1, z) ∈ e.source :=
    (continuousAt_const.prodMk continuousAt_id).eventually (e.open_source.mem_nhds heMem)
  obtain ⟨ε, hε, hεsource⟩ := Metric.eventually_nhds_iff.mp hsourceSlice
  obtain ⟨δ, hδ, hδzero⟩ := Metric.eventually_nhds_iff.mp hisolated
  let r : ℝ := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hrε : r < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left ε δ)
  have hrδ : r < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right ε δ)
  have hdisc : ∀ z ∈ closedBall q.2 r, (q.1, z) ∈ e.source := by
    intro z hz
    exact hεsource ((mem_closedBall.mp hz).trans_lt hrε)
  have hboundary : ∀ z ∈ sphere q.2 r, f (q.1, z) ≠ 0 := by
    intro z hz
    apply hδzero (by rw [mem_sphere.mp hz]; exact hrδ)
    change z ≠ q.2
    intro heq
    have hd := mem_sphere.mp hz
    rw [heq, dist_self] at hd
    exact hr.ne hd
  have hroots := holomorphic_parameter_zero_persistence e.open_source
    (hf.mono heSource) hr hdisc hfq hboundary
  have htPoint : (0, q.1) ∈ e.target := hePoint ▸ e.map_source heMem
  have hiPoint : AnalyticAt ℂ e.symm (0, q.1) := hePoint ▸ heInv
  have htNear : ∀ᶠ y : ℂ × (Fin 1 → ℂ) in 𝓝 (0, q.1), y ∈ e.target :=
    e.open_target.mem_nhds htPoint
  have hnearTarget : ∀ᶠ w in 𝓝 q.1,
      (0, w) ∈ e.target ∧ AnalyticAt ℂ e.symm (0, w) :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (htNear.and hiPoint.eventually_analyticAt)
  have hgraph : ∀ᶠ w in 𝓝 q.1,
      (0, w) ∈ e.target ∧ AnalyticAt ℂ e.symm (0, w) ∧ f (e.symm (0, w)) = 0 := by
    filter_upwards [hroots, hnearTarget] with w hw ht
    obtain ⟨z, _hz, hzs, hfz⟩ := hw
    have hez : e (w, z) = (0, w) := by
      rw [heFun]
      exact Prod.ext (hzeros (w, z) (heSource hzs) hfz) rfl
    have hinv : e.symm (0, w) = (w, z) := by
      rw [← hez]
      exact e.left_inv hzs
    exact ⟨ht.1, ht.2, by rw [hinv]; exact hfz⟩
  obtain ⟨ρ, hρ, hρgraph⟩ := Metric.eventually_nhds_iff.mp hgraph
  let w : ℂ → (Fin 1 → ℂ) := fun z => q.1 + ((ρ : ℂ) * z) • (1 : Fin 1 → ℂ)
  let γ : ℂ → ((Fin 1 → ℂ) × ℂ) := fun z => e.symm (0, w z)
  have hw {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : dist (w z) q.1 < ρ := by
    rw [dist_eq_norm]
    simp only [w, add_sub_cancel_left, norm_smul, norm_one, mul_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.mp hz)
  have hwAnalytic (z : ℂ) : AnalyticAt ℂ w z :=
    analyticAt_const.add ((analyticAt_const.mul analyticAt_id).smul analyticAt_const)
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro z hz
    have harg : AnalyticAt ℂ (fun ζ : ℂ => ((0 : ℂ), w ζ)) z :=
      analyticAt_const.prod (hwAnalytic z)
    exact (hρgraph (hw hz)).2.1.comp (f := fun ζ : ℂ => ((0 : ℂ), w ζ)) (x := z) harg
  · intro z hz t ht heq
    have hwt : w z = w t :=
      ((heCoords (0, w z) (hρgraph (hw hz)).1).2).symm.trans
        ((congrArg Prod.fst heq).trans ((heCoords (0, w t) (hρgraph (hw ht)).1).2))
    have h0 := congrFun hwt 0
    simp only [w, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h0
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') (add_left_cancel h0)
  · intro z hz
    exact ⟨heSource (e.map_target (hρgraph (hw hz)).1), (hρgraph (hw hz)).2.2⟩

end LowDimensionalTopology.Geometry.SeveralComplexVariables
