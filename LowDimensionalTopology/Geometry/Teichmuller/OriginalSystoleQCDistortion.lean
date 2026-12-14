module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSystole
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWolpert
public import LowDimensionalTopology.Geometry.Teichmuller.CompactGenusSystoleInvariance

/-!
# Quasiconformal distortion of the original full closed-geodesic systole

The actual original systole is the infimum over all original closed
geodesics, including their full traversals. Its nonempty spectrum has an
actual least geodesic; Wolpert supplies an actual image geodesic. If one
original geodesic space is empty, the inverse QC map shows the other one is
empty too, retaining the original real empty-infimum convention.

The same bounds transport membership in the existing compact-genus thick
part, with threshold divided by the same QC constant. No simple-spectrum
replacement, new systole definition or nonemptiness premise is introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set

namespace LowDimensionalTopology.Geometry.Surfaces

universe u

private theorem originalHyperbolicSystole_le_mul_of_isKQCRS
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (N : HyperbolicSurfaceModel S.toRiemannSurface) (f : X ≃ₜ Y) {K : ℝ}
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsKQCRS f K) :
    originalHyperbolicSystole S N ≤ K * originalHyperbolicSystole R M := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  by_cases hM : Nonempty (OriginalClosedGeodesic M)
  · obtain ⟨_hpos, q, _hnon, hq, _hmin⟩ :=
      R.originalHyperbolicSystole_pos_attained M hM
    obtain ⟨r, _hfree, _hlower, hupper⟩ := q.exists_wolpert_image N f hf
    have hb : BddBelow (originalClosedGeodesicLengthSpectrum N) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact s.length_toReal_pos.le
    have hN : originalHyperbolicSystole S N ≤ r.length.toReal :=
      csInf_le hb ⟨r, rfl⟩
    exact hN.trans (hupper.trans_eq (congrArg (fun ℓ : ℝ => K * ℓ) hq))
  · have hMempty : originalClosedGeodesicLengthSpectrum M = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨q, rfl⟩
      exact hM ⟨q⟩
    have hNempty : originalClosedGeodesicLengthSpectrum N = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨r, rfl⟩
      obtain ⟨q, _hq⟩ := r.exists_wolpert_image M f.symm
        (LiZhongQC.s29_m_isKQCRS_symm hf)
      exact hM ⟨q⟩
    simp [originalHyperbolicSystole, hMempty, hNempty]

/-- The unchanged full original systoles satisfy both Wolpert bounds for
the same actual quasiconformal map and the same admissible constant. -/
theorem originalHyperbolicSystole_qc_bounds
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (N : HyperbolicSurfaceModel S.toRiemannSurface) (f : X ≃ₜ Y) {K : ℝ}
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsKQCRS f K) :
    originalHyperbolicSystole R M / K ≤ originalHyperbolicSystole S N ∧
      originalHyperbolicSystole S N ≤ K * originalHyperbolicSystole R M := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hf.1
  refine ⟨?_, originalHyperbolicSystole_le_mul_of_isKQCRS R S M N f hf⟩
  apply (div_le_iff₀ hK).2
  simpa only [mul_comm] using originalHyperbolicSystole_le_mul_of_isKQCRS
    S R N M f.symm (LiZhongQC.s29_m_isKQCRS_symm hf)

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

/-- An actual `K`-QC map sends membership of the existing original thick
part at threshold `ε` to membership at threshold `ε / K`. -/
theorem compactGenusThickPart_mk_mem_of_isKQCRS
    {g : ℕ} (hg : 2 ≤ g) (ε : ℝ) (S T : CompactGenusSurface g)
    (f : S.carrier ≃ₜ T.carrier) {K : ℝ}
    (hf : letI := S.surface.toRiemannAtlas.toChartedSpace
      letI := T.surface.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsKQCRS f K)
    (hS : CompactGenusModuliSpace.mk S ∈ compactGenusThickPart hg ε) :
    CompactGenusModuliSpace.mk T ∈ compactGenusThickPart hg (ε / K) := by
  let := S.surface.toRiemannAtlas.toChartedSpace
  let := T.surface.toRiemannAtlas.toChartedSpace
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hf.1
  have hsource := (compactGenusThickPart_mk_iff hg ε S).1 hS
  have hbounds := originalHyperbolicSystole_qc_bounds S.surface T.surface
    (S.surface.hyperbolicOfGenusGeTwo hg S.hasGenus).model
    (T.surface.hyperbolicOfGenusGeTwo hg T.hasGenus).model f hf
  apply (compactGenusThickPart_mk_iff hg (ε / K) T).2
  exact (div_le_div_of_nonneg_right hsource hK.le).trans hbounds.1

end LowDimensionalTopology.Geometry.Teichmuller
