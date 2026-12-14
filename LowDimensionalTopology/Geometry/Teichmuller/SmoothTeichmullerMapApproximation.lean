module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFixedTargetSequence
public import LowDimensionalTopology.Geometry.Teichmuller.NativeExtremalCoefficientRegularization
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerExtremalMaps

/-!
# Smooth approximation of an actual Teichmüller map into its fixed target

The original initial quadratic differential gives the concrete sequence
`k * a / sqrt(normSq a + (1 / (n + 1))^2)`. Its bound, smoothness and deck
equations are already proved. Its almost-everywhere limit is the supplied
map's actual lifted coefficient. The genuine Bers convergence theorem and
fixed-target correction then give the claimed original tensor bound.

The actual extremal and uniformization interfaces reuse Wu Xiaobin's
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC GammaMeasurableBeltrami

universe u

/-- On the unchanged original surfaces of genus greater than one, the
supplied Teichmüller map has smooth positive representatives in its exact
homotopy class with intrinsic coefficient norm at most `k + ε`. -/
theorem exists_smooth_teichmullerMap_approximation
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) (f : X ≃ₜ Y)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (q' : HolomorphicQuadraticDifferential S.toRiemannAtlas) {k : ℝ}
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsTeichmullerMap f q q' k)
    {ε : ℝ} (hε : 0 < ε) :
    letI := R.compactSpace
    ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
      (hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
      ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
        (ContinuousMap.ofClass f) ∧ (F.beltrami hF).supNorm ≤ k + ε := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  let := R.t2Space
  let := S.t2Space
  let := R.connectedSpace
  let := S.connectedSpace
  let := R.compactSpace
  let := S.compactSpace
  have hS : S.HasGenus g := by
    obtain ⟨e⟩ := hR
    exact ⟨f.symm.trans e⟩
  obtain ⟨Γ, p, hΓ, hfree, hp⟩ := s22hg_exists_fuchsian_uniformization hg (R.hasSourceGenus hR)
  obtain ⟨Δ, pS, hΔ, hfreeΔ, hpS⟩ := s22hg_exists_fuchsian_uniformization hg (S.hasSourceGenus hS)
  obtain ⟨K, hK⟩ := hf.qc
  have hμ : IsBeltramiCoeff (s27u_liftCoeff p f) upperHalf k := by
    refine ⟨(s27u_liftCoeff_isBeltramiCoeff hp hK).1, ?_⟩
    filter_upwards [s27v_liftCoeff_teichmullerMap hp hf] with z hz
    rw [hz.2, norm_div, norm_mul, Complex.norm_of_nonneg hf.k_nonneg,
      Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
      mul_div_assoc, div_self (norm_ne_zero_iff.mpr hz.1), mul_one]
  let μ : Ball Γ := ofCoefficientBall hf.k_nonneg hf.k_lt_one hμ
    (s27u_liftCoeff_isGammaCompatible hp f)
  have hμnorm : ‖μ.val‖ ≤ k :=
    norm_ofCoefficient_le hf.k_nonneg hμ (s27u_liftCoeff_isGammaCompatible hp f)
  have hμrep : μ.val.val =ᵐ[volume] fun z : ℍ => s27u_liftCoeff p f (z : ℂ) :=
    ofCoefficient_coe_ae hμ (s27u_liftCoeff_isGammaCompatible hp f)
  have hμplane : planeRepresentative μ.val.val =ᵐ[volume.restrict upperHalf]
      s27u_liftCoeff p f := by
    apply ae_plane_iff.mpr
    filter_upwards [hμrep] with z hz
    exact (planeRepresentative_coe _ z).trans hz
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => one_div_pos.mpr (by positivity)
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let μn : ℕ → Ball Γ := fun n =>
    ExtremalRegularization.nativeBall R p hp q hf.k_nonneg hf.k_lt_one (hδ n)
  let σ : ℕ → ℂ → ℂ := fun n => ExtremalRegularization.coefficient R p q k (δ n)
  have hbound : ∀ n, ‖(μn n).val‖ ≤ k := fun n =>
    ExtremalRegularization.norm_nativeBall_le R p hp q hf.k_nonneg hf.k_lt_one (hδ n)
  have hconv : ∀ᵐ z : ℍ ∂volume,
      Tendsto (fun n => (μn n).val.val z) atTop (𝓝 (μ.val.val z)) := by
    filter_upwards [hμrep,
      ExtremalRegularization.nativeBall_tendsto_ae R p hp S f q q' hf
        hf.k_nonneg hf.k_lt_one δ hδ hδ0] with z hz ht
    rw [hz]
    exact ht
  have hB := BersWeighted.automorphicProjection_tendsto_of_ae R hg hR hΓ hp
    hf.k_nonneg hf.k_lt_one hbound hμnorm hconv
  apply TeichmullerSpace.exists_smooth_fixedTarget_of_coefficient_sequence R hg hR
    hΓ hfree hp S hS f hf.qc hΔ hfreeΔ hpS μn μ hf.k_nonneg hf.k_lt_one hbound σ
    (fun n => ExtremalRegularization.coefficient_contDiffOn R p hp q k (hδ n))
    (fun n z _ => ExtremalRegularization.norm_coefficient_le R p q hf.k_nonneg (hδ n) z)
    (fun n => ExtremalRegularization.nativeBall_plane_ae R p hp q hf.k_nonneg hf.k_lt_one (hδ n))
    hB _ hε
  exact TeichmullerSpace.coefficientProjectionBall_realization R hg hR
    (canonicalHandleGroupPresentation g) hΓ hfree hp μ
    ({ X := S.toSourceClosedRS, marking := f, qc := hf.qc } : MarkedRS X) hμplane.symm

end LowDimensionalTopology.Geometry.Teichmuller
