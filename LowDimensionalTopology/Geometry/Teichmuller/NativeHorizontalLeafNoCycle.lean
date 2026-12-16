module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteHorizontalCycleCarrierProof
public import LowDimensionalTopology.Geometry.Teichmuller.ActualHorizontalLeafLoop
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteHorizontalCycle
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGeodesicPolygonConsumers

/-!
# No actual embedded horizontal leaf circle

The proved carrier theorem supplies a same-trace admissible path, and the
finite horizontal-side theorem makes it locally geodesic. The proved polygon
results then make the loop constant, contradicting its supplied embedding.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- An actual embedded horizontal leaf circle cannot exist, using the proved
carrier, zero-ray, polygon-extraction and angle results. -/
theorem native_horizontal_leaf_loop_false
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      ∀ {a : UpperHalfPlane} (C : Path a a),
        IsActualHorizontalLeafLoop (utm_liftQD (q : X → ℂ → ℂ) p) C → False := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  intro a C hC
  obtain ⟨δ, _htrace, hδinj, hSmooth, n, hn, cuts, hcuts, h0, h1, hzeros, hhorizontal⟩ :=
    (nativeFiniteHorizontalCycleCarrier_proved R q hq (Γ := Γ) (p := p)) hp C hC
  have hgeo : IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ := by
    exact native_finite_horizontal_cycle_isPhiGeodesic R q hq hp δ
      hSmooth hδinj n hn cuts hcuts h0 h1 hzeros hhorizontal
  have hconstant : ∀ u : unitInterval, δ u = a := by
    exact nativeQuadraticGeodesic_loop_constant_of_polygon_inputs
      R q hq hp a δ hgeo
  let uHalf : unitInterval := ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩
  have h0mem : (0 : unitInterval) ∈ Ico (0 : unitInterval) 1 :=
    ⟨le_rfl, zero_lt_one⟩
  have hHalfmem : uHalf ∈ Ico (0 : unitInterval) 1 := by
    change ((0 : unitInterval) : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < ((1 : unitInterval) : ℝ)
    norm_num only [Set.Icc.coe_zero, Set.Icc.coe_one]
    exact ⟨True.intro, True.intro⟩
  have htime : (0 : unitInterval) = uHalf :=
    hδinj h0mem hHalfmem ((hconstant 0).trans (hconstant uHalf).symm)
  have hval : (0 : ℝ) = 1 / 2 := by
    simpa only [Set.Icc.coe_zero, uHalf] using
      congrArg (fun u : unitInterval => (u : ℝ)) htime
  norm_num at hval

end LowDimensionalTopology.Geometry.Teichmuller
