module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskGlobalPlanes

/-! # The open family of graph lines meeting two open disks -/

@[expose] public section
noncomputable section

open Set Function Filter
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic AnalyticZeroLines Envelope Collapse

def graphMeets (U : Set Point) : Set Point := {p | (line (.inr p) ∩ U).Nonempty}

theorem graphMeets_open {U : Set Point} (hU : IsOpen U) : IsOpen (graphMeets U) := by
  have he : graphMeets U = ⋃ t : ℝ, (fun p : Point => linePoint (.inr p) t) ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      exact mem_iUnion.mpr ⟨t, ht⟩
    · rintro hp
      obtain ⟨t, ht⟩ := mem_iUnion.mp hp
      exact ⟨linePoint (.inr p) t, mem_range_self t, ht⟩
  rw [he]
  apply isOpen_iUnion
  intro t
  exact hU.preimage (continuous_const.prodMk ((continuous_fst.mul continuous_const).add continuous_snd))

theorem graphMeets_inter_nonempty {U V : Set Point} (hV : IsOpen V)
    (hUn : U.Nonempty) (hVn : V.Nonempty) : (graphMeets U ∩ graphMeets V).Nonempty := by
  obtain ⟨a, ha⟩ := hUn
  obtain ⟨b, hb, hba⟩ := (dense_of_mem_residual
    (show (line (.inl a.1))ᶜ ∈ residual Point from meagre_line (.inl a.1))).inter_open_nonempty V hV hVn
  have hne : b.1 ≠ a.1 := fun h => hba ⟨b.2, Prod.ext h.symm rfl⟩
  let m := (b.2-a.2)/(b.1-a.1)
  have hm : m*(b.1-a.1) = b.2-a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  let p : Point := (m, a.2-m*a.1)
  refine ⟨p, ⟨a, ⟨a.1, ?_⟩, ha⟩, ⟨b, ⟨b.1, ?_⟩, hb⟩⟩
  · refine Prod.ext rfl ?_
    change m*a.1+(a.2-m*a.1) = a.2
    ring
  · refine Prod.ext rfl ?_
    change m*b.1+(a.2-m*a.1) = b.2
    linear_combination hm

def realChartSet (U : Set ℂ) : Set Point := Complex.equivRealProdCLM.symm ⁻¹' U

theorem realChartSet_open {U : Set ℂ} (hU : IsOpen U) : IsOpen (realChartSet U) :=
  hU.preimage Complex.equivRealProdCLM.symm.continuous

theorem realChartSet_nonempty {U : Set ℂ} (hU : U.Nonempty) : (realChartSet U).Nonempty := by
  obtain ⟨z, hz⟩ := hU
  exact ⟨Complex.equivRealProdCLM z, by simpa only [realChartSet, mem_preimage,
    ContinuousLinearEquiv.symm_apply_apply] using hz⟩

theorem graph_point_lift {U : Set ℂ} (hUd : U ⊆ Metric.ball 0 1) {x : Point}
    (hx : x ∈ realChartSet U) : ∃ z : ℍ, kleinPoint z = x ∧ halfPlaneKleinCoordinate z ∈ U := by
  have hd := hUd hx
  rw [← range_halfPlaneKleinCoordinate] at hd
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_, hz ▸ hx⟩
  change Complex.equivRealProdCLM (halfPlaneKleinCoordinate z) = x
  rw [hz, ContinuousLinearEquiv.apply_symm_apply]

theorem native_graph_meets {U V : Set ℂ} (hUd : U ⊆ Metric.ball 0 1)
    (hVd : V ⊆ Metric.ball 0 1) {p : Point}
    (hpU : p ∈ graphMeets (realChartSet U)) (hpV : p ∈ graphMeets (realChartSet V)) :
    ∃ L : HalfPlaneLine,
      (∀ z : ℍ, z ∈ L.carrier ↔ complexAffineLift (halfPlaneKleinCoordinate z) ∈ graphPlane p) ∧
      (∃ z ∈ L.carrier, halfPlaneKleinCoordinate z ∈ U) ∧
      (∃ z ∈ L.carrier, halfPlaneKleinCoordinate z ∈ V) := by
  obtain ⟨x, hxL, hxU⟩ := hpU
  obtain ⟨y, hyL, hyV⟩ := hpV
  obtain ⟨z, hzx, hzU⟩ := graph_point_lift hUd hxU
  obtain ⟨w, hwy, hwV⟩ := graph_point_lift hVd hyV
  obtain ⟨L, hL⟩ := native_of_affine ⟨x, hxL, ⟨z, hzx⟩⟩
  refine ⟨L, fun q => ?_, ⟨z, (hL z).mpr (hzx ▸ hxL), hzU⟩,
    ⟨w, (hL w).mpr (hwy ▸ hyL), hwV⟩⟩
  exact (hL q).trans (mem_line_iff (.inr p) (kleinPoint q))

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
