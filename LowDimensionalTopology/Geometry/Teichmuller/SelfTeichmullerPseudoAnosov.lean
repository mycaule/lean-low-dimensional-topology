module

public import LowDimensionalTopology.Geometry.Teichmuller.SelfAxisMeasuredFoliations
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticFoliationTransversePair
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSelfNormalization

/-! Actual normalized self-Teichmüller maps are genuine pseudo-Anosov homeomorphisms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The actual self-axis map, with its area normalization, preserves a genuine
nondegenerate transverse measured pair in the original smooth structure. -/
theorem selfAxis_isPseudoAnosov
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {K : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsAxisTeichmullerMap f (q : X → ℂ → ℂ) ((K : ℂ) • (q : X → ℂ → ℂ)) K)
    (hK : 1 < K) : IsPseudoAnosov R f := by
  let := R.toRiemannAtlas.toChartedSpace
  have hq : q ≠ 0 := fun h => hf.initial_ne (congrArg Subtype.val h)
  obtain ⟨F, G, hF, hμF, hFn, hG, hμG, hGn, hFG⟩ :=
    exists_canonicalQuadraticMeasuredFoliation_transverse_pair_proved R (-q) (neg_ne_zero.mpr hq)
  have hG' : IsHorizontalFoliationAtlasOf R q G.atlas := by simpa only [neg_neg] using hG
  have hμG' : HasCanonicalQuadraticTransverseMeasure R q G.atlas G.transverse := by
    simpa only [neg_neg] using hμG
  exact selfAxis_isPseudoAnosov_of_transverse_pair F G hF hG' hμF hμG' hFn hGn hFG hf hK

theorem selfTeichmuller_isPseudoAnosov
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
    (hk : 0 < k) : IsPseudoAnosov R f := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.connectedSpace
  let := R.isManifold
  apply selfAxis_isPseudoAnosov R q (IsAxisTeichmullerMap.of_teichmuller hf)
  apply (lt_div_iff₀ (sub_pos.mpr hf.k_lt_one)).mpr
  linarith

/-- A sharp actual Teichmüller square supplies the required normalization. -/
theorem selfSharpTeichmuller_isPseudoAnosov
    (q r w v : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k c : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f q r k)
    (hh : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap (f.trans f) w v c)
    (hk : 0 < k) (hc : c = (k + k) / (1 + k * k)) : IsPseudoAnosov R f := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := R.isManifold
  have hr := teichmullerSelf_terminal_of_sharp_square hf hh hk hc
  rw [hr] at hf
  exact selfTeichmuller_isPseudoAnosov R q hf hk

end LowDimensionalTopology.Geometry.Teichmuller
