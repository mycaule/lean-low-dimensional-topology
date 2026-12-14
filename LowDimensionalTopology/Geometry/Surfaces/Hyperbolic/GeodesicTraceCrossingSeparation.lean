module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceStrips
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegion.CollarWidth

/-! The actual embedded collar separates consecutive crossings of a fixed trace.
This is the metric collar argument used, for example, in P. Buser,
Geometry and Spectra of Compact Riemann Surfaces. The canonical
collar and covering results here are the project's credited native interfaces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A fixed actual simple geodesic has a positive native collar scale.
Two crossings of any different complete covering line are separated by at
least that scale in its actual unit-speed parameter. -/
theorem OriginalClosedGeodesic.exists_crossing_parameter_separation
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (r : OriginalClosedGeodesic M)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ → ℍ, IsHGeodesicParam γ →
      ¬ range (M.halfPlaneCover ∘ γ) ⊆ range r.curve →
      ∀ s t : ℝ, s < t → M.halfPlaneCover (γ s) ∈ range r.curve →
        M.halfPlaneCover (γ t) ∈ range r.curve → ε ≤ t - s := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, _hAΓ, _hcov, haxis, _hO, _hLO, hstrip⟩ :=
    r.exists_canonical_trace_strip hp hr
  let L := hHyperbolicAxis A hA ht
  let ε := collarHalfWidth (hTranslationLength (hSLIsometry A))
  have hε : 0 < ε := collarHalfWidth_pos (hHyperbolic_translationLength_pos A hA ht)
  have htube : hCanonicalRegion A = {z : ℍ | L.pointDist z < ε} :=
    canonical_region_hyperbolic_tube A ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  refine ⟨ε, hε, ?_⟩
  intro γ hγ hnot s t hst hs ht'
  by_contra hsep
  have hnear : t - s < ε := lt_of_not_ge hsep
  obtain ⟨v, hv, hpv⟩ := haxis ▸ hs
  obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v (γ s)).mp hpv
  have hdeck := (hΓ g).mp hg
  have hdeckinv := (hΓ g⁻¹).mp (Γ.inv_mem hg)
  have hnear' : dist (g⁻¹ • γ t) v < ε := by
    calc
      dist (g⁻¹ • γ t) v = dist (g⁻¹ • γ t) (g⁻¹ • γ s) := by rw [← hgv, inv_smul_smul]
      _ = dist (γ t) (γ s) := (isometry_smul ℍ g⁻¹).dist_eq _ _
      _ = t - s := by rw [hγ.1.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
      _ < ε := hnear
  have hinside : g⁻¹ • γ t ∈ hCanonicalRegion A := by
    rw [htube]
    exact (Metric.infDist_le_dist_of_mem hv).trans_lt hnear'
  have htrace : M.halfPlaneCover (g⁻¹ • γ t) ∈ range r.curve := by
    rwa [hdeckinv]
  have hvt : g⁻¹ • γ t ∈ L.carrier := hstrip ▸ ⟨hinside, htrace⟩
  let N := L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ g)
  have hN : N.carrier = (fun z : ℍ => g • z) '' L.carrier :=
    L.realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ g)
  have hsN : γ s ∈ N.carrier := hN.symm ▸ ⟨v, hv, hgv⟩
  have htN : γ t ∈ N.carrier := hN.symm ▸
    ⟨g⁻¹ • γ t, hvt, smul_inv_smul g (γ t)⟩
  have hline : range γ = N.carrier := isHLine_eq_of_two_points hγ.2 N.isHLine
    (hγ.1.injective.ne hst.ne) (mem_range_self s) (mem_range_self t) hsN htN
  apply hnot
  rintro x ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hN ▸ (hline ▸ mem_range_self a)
  change M.halfPlaneCover (γ a) ∈ range r.curve
  rw [← hba, hdeck, haxis]
  exact ⟨b, hb, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
