/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularArbitraryTargetPath
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularDisjointClassLengths
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseMarkedDisjointness

/-! Actual angular coordinate paths through every marked target preserve
the full marked length of a disjoint simple geodesic. In particular a
three-block transverse length is unchanged by setting any other angle. -/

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
/-- The constructed angular coordinate path keeps the full original
marked length of any actual simple geodesic disjoint from its selected
cuff. The raw coefficient class supplies that length at every parameter. -/
theorem OriginalFNRealization.exists_angular_coordinate_path_preserving_disjoint_length
    (m : MarkedRiemannSurface.{0, 0} R)
    {N₁ : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (D₁ : OriginalFNRealization N₁ inc) (t₀₁ : OriginalFNMarkedTransport D₀ m D₁)
    (α : LiZhongQC.Loop X) (r : OriginalClosedGeodesic N₁)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → m.carrier))
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨m.markingMap α.1, α.2.map m.markingMap.continuous⟩ r.toLoop)
    (k : Fin (3 * g - 3)) (hdis : Disjoint (range (D₁.cuff k).curve) (range r.curve)) :
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m)
    ∃ (a : ℝ), a ≠ 0 ∧ ∃ δ : C(ℝ, TeichmullerSpace.{0, 0} R),
      δ 0 = TeichmullerSpace.mk m ∧
      (∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
        ((F x₀).1, Function.update (F x₀).2 k ((F x₀).2 k + a * t))) ∧
      ∀ t, frickeGeodesicLength R hg hgenus hA hAlt α
          (nativeFrickeHomeomorph hA hAlt (δ t)) =
        frickeGeodesicLength R hg hgenus hA hAlt α x₀ := by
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
  have hlength (t : ℝ) : frickeGeodesicLength R hg hgenus hA hAlt α
      (nativeFrickeHomeomorph hA hAlt (δ t)) = r.length.toReal := by
    obtain ⟨n, hn, hclass⟩ := hclasses t
    have hlen := originalDisjointGeodesic_marked_length_of_raw_coefficient
      m.surface hg hmgenus (D₁.cuff k) r (D₁.simple k) hr hdis hp A Q s hs hAΓ hcov hQA
      t (μ t) n hclass.symm (hcoeff t)
    change markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α
      ((nativeFrickeHomeomorph hA hAlt).symm (nativeFrickeHomeomorph hA hAlt (δ t))) = _
    rw [Homeomorph.symm_apply_apply, ← hn,
      markedGeodesicLength_composed_of_freelyHomotopic R (Nat.succ_le_of_lt hg) hgenus
        m hmgenus α r.toLoop hfree n]
    exact hlen
  refine ⟨_, ?_, δ, hzero, hcoords, fun t => (hlength t).trans ?_⟩
  · apply mul_ne_zero
    · split_ifs <;> norm_num
    · exact (div_pos (mul_pos (by norm_num) Real.pi_pos) (D₁.cuff k).length_toReal_pos).ne'
  · have hbase := hlength 0
    rw [hzero] at hbase
    exact hbase.symm

/-- At every actual Fricke point, one may prescribe any other full real
angle while preserving all lengths and the same selected transverse
length. All disjointness and actual marked representatives are produced. -/
theorem OriginalFNThreeBlockData.exists_other_real_angle_preserving_tau0_length
    (T : OriginalFNThreeBlockData D₀) (j k : Fin (3 * g - 3)) (hkj : k ≠ j)
    (x : nativeFrickeImage hA) (angle : ℝ) :
    ∃ y : nativeFrickeImage hA,
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ y =
        ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).1,
          Function.update (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).2 k angle) ∧
      frickeGeodesicLength R hg hgenus hA hAlt (T.tau0 j).toLoop y =
        frickeGeodesicLength R hg hgenus hA hAlt (T.tau0 j).toLoop x := by
  classical
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  obtain ⟨m, hm⟩ := Quotient.exists_rep ((nativeFrickeHomeomorph hA hAlt).symm x)
  change TeichmullerSpace.mk m = (nativeFrickeHomeomorph hA hAlt).symm x at hm
  have hx : nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m) = x := by
    rw [hm, (nativeFrickeHomeomorph hA hAlt).apply_symm_apply]
  let N := (chosenCanonicalModel hA m).model
  obtain ⟨⟨D₁, t₀₁⟩⟩ := D₀.exists_marked_realization hg hgenus m N
  obtain ⟨r, hr, hfree, hdis⟩ :=
    T.exists_marked_tau0_disjoint_other_cuff R hg hgenus m D₁ t₀₁ j k hkj
  obtain ⟨a, ha, δ, _hzero, hcoords, hlength⟩ :=
    OriginalFNRealization.exists_angular_coordinate_path_preserving_disjoint_length
      R hg hgenus hA hAlt D₀ φ Θ hφ hΘ m D₁ t₀₁ (T.tau0 j).toLoop r hr hfree k hdis
  let t := (angle - (F x).2 k) / a
  have harith : (F x).2 k + a * t = angle := by
    dsimp only [t]
    field_simp
    ring
  refine ⟨nativeFrickeHomeomorph hA hAlt (δ t), ?_, ?_⟩
  · have h := hcoords t
    rw [hx, harith] at h
    exact h
  · have h := hlength t
    rw [hx] at h
    exact h

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
