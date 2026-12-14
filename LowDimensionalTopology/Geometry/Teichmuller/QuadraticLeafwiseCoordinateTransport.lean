module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticArcMeasureParameters
public import Mathlib.Topology.LocallyConstant.Basic

/-! Leafwise point tracks preserve natural heights while they remain in one flat chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas} {A : SingularFoliationAtlas R}

theorem horizontalAtlas_chart_natural_samePlaques
    (hA : IsHorizontalFoliationAtlasOf R q A)
    {e n : OpenPartialHomeomorph X ℂ} (he : e ∈ A.charts)
    (hn : IsQuadraticNaturalLeafChart R q n) {p : X} (hp : p ∈ e.source ∩ n.source) :
    LocallySamePlaques e n p := by
  obtain ⟨d, hd, N, hN, hdN⟩ := hA.2 p (hn.1 hp.2)
  have hpD : p ∈ d.source ∩ N.source := by
    obtain ⟨W, _, hpW, hsub, _⟩ := hdN
    exact hsub hpW
  exact ((A.compatible e he d hd p ⟨hp.1, hpD.1⟩).trans hdN).trans
    (quadraticNaturalLeafCharts_locallySamePlaques hN hn ⟨hpD.2, hp.2⟩)

/-- A specified natural chart gives a monotone compact coordinate on each nearby transverse arc. -/
theorem exists_monotone_natural_subinterval
    (hA : IsHorizontalFoliationAtlasOf R q A) (α : A.TransverseArc)
    {n : OpenPartialHomeomorph X ℂ} (hn : IsQuadraticNaturalLeafChart R q n)
    (t : unitInterval) (ht : α.curve t ∈ n.source) :
    ∃ a b : unitInterval, a ≤ b ∧ Icc a b ∈ 𝓝 t ∧
      (∀ u ∈ Icc a b, α.curve u ∈ n.source) ∧
        (StrictMonoOn (fun u => (n (α.curve u)).im) (Icc a b) ∨
          StrictAntiOn (fun u => (n (α.curve u)).im) (Icc a b)) := by
  obtain ⟨P, hP⟩ := exists_quadraticTransverseCoordinatePatch hA α t
  obtain ⟨W, hWo, htW, hWsub, hW⟩ := quadraticNaturalLeafCharts_abs_difference P.natural hn
    ⟨P.source t (mem_of_mem_nhds hP), ht⟩
  have hN : P.interval ∩ α.curve ⁻¹' W ∈ 𝓝 t := inter_mem hP
    (α.curve.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds htW))
  obtain ⟨a, b, htab, habN, habsub⟩ := exists_Icc_mem_subset_of_mem_nhds hN
  have hsource : ∀ u ∈ Icc a b, α.curve u ∈ n.source := fun u hu => (hWsub (habsub hu).2).2
  have hcont : ContinuousOn (fun u => (n (α.curve u)).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn (n.continuousOn.comp α.curve.continuous.continuousOn hsource)
  have hinj : (Icc a b).InjOn (fun u => (n (α.curve u)).im) := by
    intro u hu v hv huv
    change (n (α.curve u)).im = (n (α.curve v)).im at huv
    have habs := hW (α.curve v) (habsub hv).2 (α.curve u) (habsub hu).2
    rw [huv, sub_self, abs_zero] at habs
    have heq : P.height u = P.height v := sub_eq_zero.mp (abs_eq_zero.mp habs)
    rcases P.monotone with hm | hm
    · exact hm.injOn (habsub hu).1 (habsub hv).1 heq
    · exact hm.injOn (habsub hu).1 (habsub hv).1 heq
  exact ⟨a, b, htab.1.trans htab.2, habN, hsource,
    hcont.strictMonoOn_of_injOn_Icc' (htab.1.trans htab.2) hinj⟩

theorem leafwise_natural_height_eventually
    (hA : IsHorizontalFoliationAtlasOf R q A)
    (H : C(unitInterval × unitInterval, X))
    (hleaf : ∀ s t : unitInterval, ∃ e ∈ A.charts, ∃ J : Set unitInterval,
      IsOpen J ∧ s ∈ J ∧ ∀ r ∈ J, H (r, t) ∈ e.source ∧ (e (H (r, t))).im = (e (H (s, t))).im)
    {n : OpenPartialHomeomorph X ℂ} (hn : IsQuadraticNaturalLeafChart R q n)
    (s t : unitInterval) (hp : H (s, t) ∈ n.source) :
    ∀ᶠ r in 𝓝 s, (n (H (r, t))).im = (n (H (s, t))).im := by
  obtain ⟨e, he, J, hJo, hsJ, hJ⟩ := hleaf s t
  obtain ⟨W, hWo, hsW, _, hW⟩ := horizontalAtlas_chart_natural_samePlaques hA he hn
    ⟨(hJ s hsJ).1, hp⟩
  have hc : Continuous (fun r : unitInterval => H (r, t)) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [hJo.mem_nhds hsJ, hc.continuousAt.preimage_mem_nhds (hWo.mem_nhds hsW)] with r hrJ hrW
  exact (hW _ hrW _ hsW).mp (hJ r hrJ).2

/-- An entire point track in a common natural chart has one unchanged natural height. -/
theorem leafwise_natural_height_on_interval
    (hA : IsHorizontalFoliationAtlasOf R q A)
    (H : C(unitInterval × unitInterval, X))
    (hleaf : ∀ s t : unitInterval, ∃ e ∈ A.charts, ∃ J : Set unitInterval,
      IsOpen J ∧ s ∈ J ∧ ∀ r ∈ J, H (r, t) ∈ e.source ∧ (e (H (r, t))).im = (e (H (s, t))).im)
    {n : OpenPartialHomeomorph X ℂ} (hn : IsQuadraticNaturalLeafChart R q n)
    (a b t : unitInterval) (hsource : ∀ r ∈ Icc a b, H (r, t) ∈ n.source)
    (r s : unitInterval) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) :
    (n (H (r, t))).im = (n (H (s, t))).im := by
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hloc : IsLocallyConstant (fun u : Icc a b => (n (H (u.val, t))).im) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    exact continuous_subtype_val.continuousAt.tendsto.eventually
      (leafwise_natural_height_eventually hA H hleaf hn u.val t (hsource u.val u.property))
  exact hloc.apply_eq_of_preconnectedSpace ⟨r, hr⟩ ⟨s, hs⟩

end LowDimensionalTopology.Geometry.Teichmuller
