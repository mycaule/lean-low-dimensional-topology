/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularArbitraryTargetPath
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularDisjointClassLengths
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseMarkedIntersection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTransverseMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeMarkedLengthSpectrumContinuity

/-! Realize every transverse length function on a raw angular path
through the specified marked target and prove its global convexity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Surfaces.HandlePresentation NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ n : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA n))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ n E)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ k = E.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)

include hgenus hAlt hφ hΘ

set_option backward.isDefEq.respectTransparency false in
/-- A true transverse geodesic stays transverse in its marked class.
Its raw angular path simultaneously gives the exact affine coordinate,
the actual measured length, and a unique minimum. -/
theorem OriginalFNRealization.exists_angular_coordinate_path_transverse_minimum
    (τ : OriginalClosedGeodesic M)
    (hτ : Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X))
    (k : Fin (3 * g - 3))
    (hne : range τ.curve ≠ range (D₀.cuff k).curve)
    (hinter : (range τ.curve ∩ range (D₀.cuff k).curve).Nonempty)
    (m : MarkedRiemannSurface.{0, 0} R)
    {N₁ : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (D₁ : OriginalFNRealization N₁ inc) (t₀₁ : OriginalFNMarkedTransport D₀ m D₁) :
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m)
    ∃ (a : ℝ), a ≠ 0 ∧ ∃ δ : C(ℝ, TeichmullerSpace.{0, 0} R),
      δ 0 = TeichmullerSpace.mk m ∧
      (∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
        ((F x₀).1, Function.update (F x₀).2 k ((F x₀).2 k + a * t))) ∧
      let f := fun t => frickeGeodesicLength R hg hgenus hA hAlt τ.toLoop
        (nativeFrickeHomeomorph hA hAlt (δ t))
      StrictConvexOn ℝ univ f ∧ IsProperMap f ∧ ∃! s : ℝ, ∀ r : ℝ, f s ≤ f r := by
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  have hmgenus : m.surface.HasGenus g := by
    obtain ⟨e₀⟩ := hgenus
    exact ⟨m.marking.toHomeomorph.symm.trans e₀⟩
  obtain ⟨Γ, _hΓ, hp⟩ := N₁.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hAne, htA⟩ := (D₁.cuff k).exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hAne).mpr htA)
  obtain ⟨b, _hb, δ, μ, hzero, hcoords, hclasses, hcoeff⟩ :=
    OriginalFNRealization.exists_prescribed_angular_path_at_target R hg hgenus hA hAlt
      D₀ φ Θ hφ hΘ m D₁ t₀₁ hp k A Q s hs hAΓ hcov hQA
  obtain ⟨r, _, hfree, hrne, hrinter⟩ :=
    exists_marked_simple_geodesic_intersecting_of_original_intersecting R hg hgenus M
      (D₀.cuff k) τ (D₀.simple k) hτ hne hinter m N₁ (D₁.cuff k) (D₁.simple k)
      (t₀₁.cuff_orientation k)
  refine ⟨_, ?_, δ, hzero, hcoords, ?_⟩
  · apply mul_ne_zero
    · split_ifs <;> norm_num
    · exact (div_pos (mul_pos (by norm_num) Real.pi_pos) (D₁.cuff k).length_toReal_pos).ne'
  · dsimp only
    have hc := (frickeGeodesicLength_continuous R hg hgenus hA hAlt τ.toLoop
      τ.not_isNullHomotopicLoop).comp ((nativeFrickeHomeomorph hA hAlt).continuous.comp δ.continuous)
    refine originalCuff_transverse_length_of_raw_coefficient m.surface hg hmgenus
      (D₁.cuff k) r (D₁.simple k) hrne hrinter hp A Q s hs hAΓ hcov hQA _ hc ?_
    dsimp only
    intro t
    obtain ⟨n, hn, hclass⟩ := hclasses t
    refine ⟨μ t, n, hclass.symm, hcoeff t, ?_⟩
    change markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus τ.toLoop
      ((nativeFrickeHomeomorph hA hAlt).symm (nativeFrickeHomeomorph hA hAlt (δ t))) = _
    rw [Homeomorph.symm_apply_apply, ← hn,
      markedGeodesicLength_composed_of_freelyHomotopic R (Nat.succ_le_of_lt hg) hgenus
        m hmgenus τ.toLoop r.toLoop hfree n]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
