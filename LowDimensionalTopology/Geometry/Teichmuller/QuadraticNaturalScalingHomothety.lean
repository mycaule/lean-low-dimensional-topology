module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticTransverseMeasureExistenceProof
public import LowDimensionalTopology.Geometry.Surfaces.FoliationAtlasHomeomorph

/-! Local scaling of actual flat transverse differences gives a measured foliation homothety. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas} {A : SingularFoliationAtlas R}

def ScalesQuadraticNaturalTransversals (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (f : X ≃ₜ X) (c : ℝ) : Prop :=
  ∀ e d : OpenPartialHomeomorph X ℂ,
    IsQuadraticNaturalLeafChart R q e → IsQuadraticNaturalLeafChart R q d →
      ∀ p ∈ e.source, f p ∈ d.source →
        ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ e.source ∩ f ⁻¹' d.source ∧
          ∀ x ∈ W, ∀ y ∈ W,
            |(d (f y)).im - (d (f x)).im| = c * |(e y).im - (e x).im|

theorem preserves_foliationAtlas_of_natural_scaling
    (hA : IsHorizontalFoliationAtlasOf R q A) {f : X ≃ₜ X} {c : ℝ} (hc : 0 < c)
    (hregular : let := R.toRiemannAtlas.toChartedSpace
      ∀ p : X, LiZhongQC.IsRegularPoint (q : X → ℂ → ℂ) p ↔
        LiZhongQC.IsRegularPoint (q : X → ℂ → ℂ) (f p))
    (hscale : ScalesQuadraticNaturalTransversals R q f c) : PreservesSingularFoliationAtlas A f := by
  let := R.toRiemannAtlas.toChartedSpace
  have hsing : ∀ p : X, p ∈ A.singular ↔ f p ∈ A.singular := by
    intro p
    rw [hA.1]
    exact not_congr (hregular p)
  refine ⟨?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hsing x).mp hx
    · intro hp
      refine ⟨f.symm p, (hsing (f.symm p)).mpr ?_, f.apply_symm_apply p⟩
      simpa only [f.apply_symm_apply] using hp
  · intro p hp
    have hreg : LiZhongQC.IsRegularPoint (q : X → ℂ → ℂ) p := by
      rw [hA.1] at hp
      simpa only [mem_ofPred_eq, not_not] using hp
    obtain ⟨e, he, n, hn, hEN⟩ := hA.2 p hreg
    obtain ⟨d, hd, m, hm, hDM⟩ := hA.2 (f p) ((hregular p).mp hreg)
    obtain ⟨U, hUo, hpU, hUsub, hU⟩ := hEN
    obtain ⟨V, hVo, hfpV, hVsub, hV⟩ := hDM
    obtain ⟨W, hWo, hpW, _, hW⟩ := hscale n m hn hm p (hUsub hpU).2 (hVsub hfpV).2
    refine ⟨e, he, d, hd, (U ∩ W) ∩ f ⁻¹' V,
      (hUo.inter hWo).inter (f.continuous.isOpen_preimage _ hVo), ⟨⟨hpU, hpW⟩, hfpV⟩, ?_, ?_⟩
    · intro x hx
      exact ⟨(hUsub hx.1.1).1, (hVsub hx.2).1⟩
    · intro x hx y hy
      have hdiff := hW x hx.1.2 y hy.1.2
      constructor
      · intro heq
        have hnat := (hU x hx.1.1 y hy.1.1).mp heq
        have hmzero : |(m (f y)).im - (m (f x)).im| = 0 := by
          rw [hdiff, hnat, sub_self, abs_zero, mul_zero]
        exact (hV (f x) hx.2 (f y) hy.2).mpr (sub_eq_zero.mp (abs_eq_zero.mp hmzero)).symm
      · intro heq
        have hnat := (hV (f x) hx.2 (f y) hy.2).mp heq
        have hprod : c * |(n y).im - (n x).im| = 0 := by
          rw [← hdiff, hnat, sub_self, abs_zero]
        have hnzero := (mul_eq_zero.mp hprod).resolve_left hc.ne'
        exact (hU x hx.1.1 y hy.1.1).mpr (sub_eq_zero.mp (abs_eq_zero.mp hnzero)).symm

theorem canonicalQuadraticArcMeasure_scale_of_natural_scaling
    (hA : IsHorizontalFoliationAtlasOf R q A) {f : X ≃ₜ X} {c : ℝ} (hc : 0 < c)
    (hscale : ScalesQuadraticNaturalTransversals R q f c)
    (α β : A.TransverseArc) (hcurve : ∀ t, β.curve t = f (α.curve t)) :
    canonicalQuadraticArcMeasure (q := q) β = ENNReal.ofReal c • canonicalQuadraticArcMeasure (q := q) α := by
  apply measure_eq_of_local_subintervals
  intro t
  obtain ⟨P, hP⟩ := exists_quadraticTransverseCoordinatePatch hA α t
  obtain ⟨Q, hQ⟩ := exists_quadraticTransverseCoordinatePatch hA β t
  have hpt : α.curve t ∈ P.chart.source := P.source t (mem_of_mem_nhds hP)
  have hft : f (α.curve t) ∈ Q.chart.source := by
    rw [← hcurve t]
    exact Q.source t (mem_of_mem_nhds hQ)
  obtain ⟨W, hWo, htW, _, hW⟩ := hscale P.chart Q.chart P.natural Q.natural (α.curve t) hpt hft
  have hN : (P.interval ∩ Q.interval) ∩ α.curve ⁻¹' W ∈ 𝓝 t := inter_mem (inter_mem hP hQ)
    (α.curve.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds htW))
  obtain ⟨a, b, _, habN, habsub⟩ := exists_Icc_mem_subset_of_mem_nhds hN
  refine ⟨a, b, habN, (measure_mono (subset_univ _)).trans_lt (canonicalQuadraticArcMeasure_finite hA β), ?_⟩
  intro u v huv hsub
  have hsubP : Icc u v ⊆ P.interval := fun x hx => (habsub (hsub hx)).1.1
  have hsubQ : Icc u v ⊆ Q.interval := fun x hx => (habsub (hsub hx)).1.2
  have hvalP := canonicalQuadraticArcMeasure_law hA α (P.subpatch u v huv hsubP)
  have hvalQ := canonicalQuadraticArcMeasure_law hA β (Q.subpatch u v huv hsubQ)
  change canonicalQuadraticArcMeasure (q := q) α (Icc u v) = ENNReal.ofReal |P.height v - P.height u| at hvalP
  change canonicalQuadraticArcMeasure (q := q) β (Icc u v) = ENNReal.ofReal |Q.height v - Q.height u| at hvalQ
  have hdiff : |Q.height v - Q.height u| = c * |P.height v - P.height u| := by
    simpa only [QuadraticTransverseCoordinatePatch.height, hcurve] using
      hW (α.curve u) (habsub (hsub ⟨le_rfl, huv⟩)).2
        (α.curve v) (habsub (hsub ⟨huv, le_rfl⟩)).2
  rw [hvalQ, smul_apply, hvalP, hdiff, ENNReal.ofReal_mul hc.le]
  rfl

/-- Local natural-coordinate scaling supplies every clause of the original measured homothety. -/
theorem canonicalQuadraticFoliationHomothety_of_natural_scaling
    (hA : IsHorizontalFoliationAtlasOf R q A) {f : X ≃ₜ X} {c : ℝ} (hc : 0 < c)
    (hregular : let := R.toRiemannAtlas.toChartedSpace
      ∀ p : X, LiZhongQC.IsRegularPoint (q : X → ℂ → ℂ) p ↔
        LiZhongQC.IsRegularPoint (q : X → ℂ → ℂ) (f p))
    (hscale : ScalesQuadraticNaturalTransversals R q f c) :
    IsMeasuredFoliationHomothety
      (⟨A, canonicalQuadraticTransverseInvariantMeasure hA⟩ : SingularMeasuredFoliation R) f c := by
  have hpres := preserves_foliationAtlas_of_natural_scaling hA hc hregular hscale
  refine ⟨hc, hpres.1, hpres.2, ?_, ?_, ?_⟩
  · exact fun α => hpres.exists_transverseArc_image α
  · intro β
    obtain ⟨α, hα⟩ := hpres.symm.exists_transverseArc_image β
    refine ⟨α, fun t => ?_⟩
    rw [hα t, f.apply_symm_apply]
  · exact canonicalQuadraticArcMeasure_scale_of_natural_scaling hA hc hscale

end LowDimensionalTopology.Geometry.Teichmuller
