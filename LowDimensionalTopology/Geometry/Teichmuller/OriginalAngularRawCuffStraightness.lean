/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawInverseAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSignedFootClocks

/-! The literal image of the original cuff is straight in the actual
raw inverse atlas. Its original full clock is retained, and no target
geodesic or target foot identification is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The image of the SAME original full cuff is locally the actual
vertical line in a genuine inverse chart of the canonical raw marking. -/
theorem originalCuff_raw_inverse_atlas_straight
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (m : X ≃ₜ Y) (t : ℝ) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let T := angularRawInverseChart pQ m (canonicalBandWidth s hs) s t
    ∀ a : ℝ, ∃ i, m (q.curve a) ∈ (T i).source ∧
      ∀ᶠ b in 𝓝 a, T i (m (q.curve b)) ∈ (HalfPlaneLine.vertical 0).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  obtain ⟨κ, hκc, _hκm, _hκs, hκproj, _hκper⟩ :=
    original_positive_normalized_cuff_clock q hp A Q s hs hAΓ hcov hQA
  let v (a : ℝ) := imaginaryAxisParam (κ a - t / 2)
  have hvc : Continuous v := imaginaryAxisParam_isometry.continuous.comp (hκc.sub continuous_const)
  have hvU (a : ℝ) : v a ∈ angularChartDomain pQ s 1 := by
    change v a ∈ hCanonicalRegion (hLogDilationSL s)
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh s * (v a).re| < (v a).im
    have he : (v a).re = 0 := rfl
    simpa only [he, mul_zero, abs_zero] using (v a).im_pos
  have hcurve (a : ℝ) : angularRawChartMap pQ m θ t 1 (v a) = m (q.curve a) := by
    change m (pQ (elementaryMap θ (-t) (imaginaryAxisParam (κ a - t / 2)))) = _
    rw [elementaryMap_imaginaryAxisParam]
    have he : κ a - t / 2 - -t / 2 = κ a := by ring
    rw [he]
    exact congrArg m (hκproj a)
  obtain ⟨htop, _hcover⟩ := originalCuff_raw_chart_topology q hq hp A Q s hs hAΓ hcov hQA m t
  dsimp only
  intro a
  obtain ⟨l, hvl, hl⟩ := (htop 1).2 (v a)
  let L := l.restrOpen (angularChartDomain pQ s 1) (htop 1).1
  have hLq : angularRawChartMap pQ m θ t 1 = (L : ℍ → Y) := hl
  let i : AngularRawInverseIndex pQ m θ s t := ⟨1, ⟨L, hLq, inter_subset_right⟩⟩
  have hva : v a ∈ L.source := ⟨hvl, hvU a⟩
  refine ⟨i, ?_, ?_⟩
  · have hh := L.map_source hva
    have he : L (v a) = m (q.curve a) := by rw [← hLq]; exact hcurve a
    exact he ▸ hh
  · have hnear := hvc.continuousAt.eventually (L.open_source.mem_nhds hva)
    filter_upwards [hnear] with b hb
    have he : L (v b) = m (q.curve b) := by rw [← hLq]; exact hcurve b
    change L.symm (m (q.curve b)) ∈ (HalfPlaneLine.vertical 0).carrier
    rw [← he, L.left_inv hb]
    rfl

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
