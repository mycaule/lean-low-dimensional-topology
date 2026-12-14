module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticLeafwiseCoordinateTransport
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.MeasureGermContinuation

/-! Canonical arc measures are invariant under actual leafwise transverse isotopies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas} {A : SingularFoliationAtlas R}

/-- Local preservation of natural heights preserves the complete measures at the
two ends of a family of actual transverse arcs. -/
theorem canonicalQuadraticArcMeasure_family_invariant
    (hA : IsHorizontalFoliationAtlasOf R q A)
    (H : C(unitInterval × unitInterval, X)) (γ : unitInterval → A.TransverseArc)
    (hγ : ∀ s t, (γ s).curve t = H (s, t))
    (hleaf : ∀ s t : unitInterval, ∃ e ∈ A.charts, ∃ J : Set unitInterval,
      IsOpen J ∧ s ∈ J ∧ ∀ r ∈ J, H (r, t) ∈ e.source ∧ (e (H (r, t))).im = (e (H (s, t))).im) :
    canonicalQuadraticArcMeasure (q := q) (γ 0) = canonicalQuadraticArcMeasure (q := q) (γ 1) := by
  apply measures_eq_of_locally_constant_germs (fun r => canonicalQuadraticArcMeasure (q := q) (γ r))
  intro s t
  obtain ⟨P, hP⟩ := exists_quadraticTransverseCoordinatePatch hA (γ s) t
  have hp : H (s, t) ∈ P.chart.source := by
    rw [← hγ s t]
    exact P.source t (mem_of_mem_nhds hP)
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp
    (H.continuous.continuousAt.preimage_mem_nhds (P.chart.open_source.mem_nhds hp))
  obtain ⟨a, b, hsab, habN, habsub⟩ := exists_Icc_mem_subset_of_mem_nhds hS
  obtain ⟨c, d, htcd, hcdN, hcdsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hP hT)
  refine ⟨Icc a b, habN, interior (Icc c d), interior_mem_nhds.mpr hcdN, ?_⟩
  intro r hr
  have hsource : ∀ u ∈ Icc c d, (γ r).curve u ∈ P.chart.source := by
    intro u hu
    rw [hγ r u]
    exact hST ⟨habsub hr, (hcdsub hu).2⟩
  have hheight : ∀ u ∈ Icc c d, (P.chart ((γ r).curve u)).im = P.height u := by
    intro u hu
    rw [hγ r u]
    change (P.chart (H (r, u))).im = (P.chart ((γ s).curve u)).im
    rw [hγ s u]
    exact leafwise_natural_height_on_interval hA H hleaf P.natural a b u
      (fun v hv => hST ⟨habsub hv, (hcdsub hu).2⟩) r s hr hsab
  have hmono : StrictMonoOn (fun u => (P.chart ((γ r).curve u)).im) (Icc c d) ∨
      StrictAntiOn (fun u => (P.chart ((γ r).curve u)).im) (Icc c d) := by
    rcases P.monotone with hm | hm
    · left
      intro u hu v hv huv
      dsimp only
      rw [hheight u hu, hheight v hv]
      exact hm (hcdsub hu).1 (hcdsub hv).1 huv
    · right
      intro u hu v hv huv
      dsimp only
      rw [hheight u hu, hheight v hv]
      exact hm (hcdsub hu).1 (hcdsub hv).1 huv
  let Q : QuadraticTransverseCoordinatePatch (q := q) A (γ r) :=
    ⟨P.chart, P.natural, c, d, htcd.1.trans htcd.2, hsource, hmono⟩
  have heq : (canonicalQuadraticArcMeasure (q := q) (γ r)).restrict (Icc c d) =
      (canonicalQuadraticArcMeasure (q := q) (γ s)).restrict (Icc c d) := by
    apply measure_restrict_Icc_eq_of_subintervals
    · exact (measure_mono (subset_univ _)).trans_lt (canonicalQuadraticArcMeasure_finite hA (γ r))
    · intro u v huv hsub
      have hsubP : Icc u v ⊆ P.interval := fun x hx => (hcdsub (hsub hx)).1
      have hvalR := canonicalQuadraticArcMeasure_law hA (γ r) (Q.subpatch u v huv hsub)
      have hvalS := canonicalQuadraticArcMeasure_law hA (γ s) (P.subpatch u v huv hsubP)
      change canonicalQuadraticArcMeasure (q := q) (γ r) (Icc u v) =
        ENNReal.ofReal |(P.chart ((γ r).curve v)).im - (P.chart ((γ r).curve u)).im| at hvalR
      change canonicalQuadraticArcMeasure (q := q) (γ s) (Icc u v) =
        ENNReal.ofReal |P.height v - P.height u| at hvalS
      rw [hvalR, hvalS, hheight v (hsub ⟨huv, le_rfl⟩), hheight u (hsub ⟨le_rfl, huv⟩)]
  exact Measure.restrict_congr_mono interior_subset heq

theorem canonicalQuadraticArcMeasure_holonomy
    (hA : IsHorizontalFoliationAtlasOf R q A) (α β : A.TransverseArc)
    (H : ContinuousMap.Homotopy α.curve β.curve) (hH : A.IsLeafwiseTransverseIsotopy α β H) :
    canonicalQuadraticArcMeasure (q := q) α = canonicalQuadraticArcMeasure (q := q) β := by
  choose γ hγ using hH.1
  have hfamily := canonicalQuadraticArcMeasure_family_invariant hA H.toContinuousMap γ hγ hH.2
  have hzero : canonicalQuadraticArcMeasure (q := q) α = canonicalQuadraticArcMeasure (q := q) (γ 0) :=
    canonicalQuadraticArcMeasure_eq_of_curve_eq hA α (γ 0) fun t => by
      exact (hγ 0 t).trans (H.map_zero_left t)
  have hone : canonicalQuadraticArcMeasure (q := q) β = canonicalQuadraticArcMeasure (q := q) (γ 1) :=
    canonicalQuadraticArcMeasure_eq_of_curve_eq hA β (γ 1) fun t => by
      exact (hγ 1 t).trans (H.map_one_left t)
  exact hzero.trans (hfamily.trans hone.symm)

end LowDimensionalTopology.Geometry.Teichmuller
