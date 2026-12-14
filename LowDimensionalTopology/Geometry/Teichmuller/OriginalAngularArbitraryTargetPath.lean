/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTargetReferenceChange

/-! Construct the complete original angular coordinate path through ANY
actual marked target, keeping all original full lengths and the same
continuous real branch. Its raw target uniformizations supply the native
models directly; no new-reference canonical coordinates are assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian NormalizedCoefficientTransport
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Retain the literal angular coefficient family in a prescribed target
uniformization. The very same curve through the original marked target
has the signed angular speed determined by its geometric left copy. -/
theorem OriginalFNRealization.exists_prescribed_angular_path_at_target
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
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
    (m : MarkedRiemannSurface.{0, 0} R)
    {N₁ : HyperbolicSurfaceModel m.surface.toRiemannSurface} (D₁ : OriginalFNRealization N₁ inc)
    (t₀₁ : OriginalFNMarkedTransport D₀ m D₁)
    {Γ : Subgroup Deck}
    (hp : let := m.surface.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ N₁.halfPlaneCover)
    (j : Fin (3 * g - 3)) (A Q : Deck) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers N₁.halfPlaneCover A (D₁.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m)
    let Δ := Γ.map (MulAut.conj Q).toMonoidHom
    ∃ b : Fin 2, OriginalFNCopyLeftGerm D₁ j b ∧
      let a : ℝ := (if b = 0 then 1 else -1) * (2 * Real.pi / (D₁.cuff j).length.toReal)
      ∃ (δ : C(ℝ, TeichmullerSpace.{0, 0} R)) (μ : ℝ → LiZhongQC.MarkedRS m.carrier),
        δ 0 = TeichmullerSpace.mk m ∧
        (∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
          ((F x₀).1, Function.update (F x₀).2 j ((F x₀).2 j + a * t))) ∧
        (∀ t, ∃ n : MarkedRiemannSurface.{0, 0} m.surface,
          TeichmullerSpace.mk (originalFNComposedMarkedSurface m n) = δ t ∧
          TeichmullerSpace.toSource m.surface (TeichmullerSpace.mk n) =
            Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := m.carrier)) (μ t)) ∧
        ∀ t, LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection N₁.halfPlaneCover Q)
            (μ t).marking =ᵐ[volume.restrict LiZhongQC.upperHalf]
          rightCosetCoefficientSum (canonicalBandWidth s hs) Δ s t := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := m.surface.toRiemannAtlas.isManifold
  let := R.compactSpace
  let := m.surface.compactSpace
  let := nativeFrickeTopology hA
  dsimp only
  have hmgenus : m.surface.HasGenus g := by
    obtain ⟨e₀⟩ := hgenus
    exact ⟨m.marking.toHomeomorph.symm.trans e₀⟩
  have he : LiZhongQC.IsQCRS m.marking.toHomeomorph :=
    m.marking.isQCRS_of_compact m.orientation_preserving
  obtain ⟨b, _v, hb, _hv, _hv₀, _hneg, μ, H, hMH⟩ :=
    OriginalFNRealization.exists_left_seam_actual_angular_markings D₁ hp j A Q s hs hAΓ hcov hQA
  have hmodels (t : ℝ) : Nonempty (HyperbolicSurfaceModel (μ t).X.toNative.toRiemannSurface) := by
    obtain ⟨N, _hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization
      (μ t).X.toNative.toRiemannSurface (source_uniformization_toNative (μ t).X (hMH t).2.1)
    exact ⟨N⟩
  let N := fun t => Classical.choice (hmodels t)
  have hex (t : ℝ) := OriginalFNRealization.exists_raw_angular_native_realization m.surface hg hmgenus D₁
    j hp A Q s hs hAΓ hcov hQA (μ t) (H t) t (hMH t).1 (hMH t).2.1 (N t)
  choose Fs hFs _hmark hclass E u F0 _hmap _hcomponent hK _hcl hproj hlabel _hclosed
    _htrace hlength hfree using hex
  let n := fun t => MarkedRiemannSurface.ofSourceRepresentative (R := m.surface) (μ t) (Fs t) (hFs t)
  let a : ℝ := (if b = 0 then 1 else -1) * (2 * Real.pi / (D₁.cuff j).length.toReal)
  have hphase (t : ℝ) (k : Fin (3 * g - 3)) :
      (E t).phase k = if k = j then D₁.phase k * Circle.exp (a * t) else D₁.phase k :=
    OriginalFNRealization.raw_angular_phases_of_topological_pants_matching D₁ j b hb hp A Q s hs hAΓ hcov hQA
      (μ t).X (μ t).marking (H t) t (hMH t).1 (hMH t).2.1 (N t) (E t)
      (hfree t) (F0 t) (hK t) (hproj t) (hlabel t) k
  let pQ := LiZhongQC.adjustProjection N₁.halfPlaneCover Q
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨γ, hγ₀, hγclass⟩ := exists_angular_native_class_path m.surface hg hmgenus hpQ θ s
    (originalCuff_angular_one_support_of_covers (D₁.cuff j) (D₁.simple j)
      hp A Q s hs hAΓ hcov hQA)
  have hnγ (t : ℝ) : TeichmullerSpace.mk (n t) = γ t := by
    apply TeichmullerSpace.toSource_injective m.surface
    exact (hclass t).trans (hγclass t (μ t) (hMH t).2.2.2)
  obtain ⟨δ, hδ₀, hδclass⟩ := continuous_original_composed_class_path
    R hg hgenus hA m hmgenus he γ hγ₀
  have hnδ (t : ℝ) : TeichmullerSpace.mk (originalFNComposedMarkedSurface m (n t)) = δ t :=
    hδclass t (n t) (hnγ t)
  refine ⟨b, hb, δ, μ, hδ₀, ?_, fun t => ⟨n t, hnδ t, hclass t⟩, fun t => (hMH t).2.2.2⟩
  exact originalFN_coordinates_of_target_pants_path_at_marked_target R hg hgenus hA hAlt D₀
      φ Θ hφ hΘ m D₁ j a δ hδ₀ (fun t => originalFNComposedMarkedSurface m (n t))
      N E (fun t => t₀₁.comp (u t)) hnδ hlength hphase

set_option backward.isDefEq.respectTransparency false in
/-- Starting at any given actual marked target, a genuine continuous raw
angular deformation preserves every full original cuff length and changes
only the selected full real angle at a nonzero constant speed. All target
realizations, marking classes, phases and branch identities are produced. -/
theorem OriginalFNRealization.exists_constructed_angular_coordinate_path_at_target
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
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
    (m : MarkedRiemannSurface.{0, 0} R)
    {N₁ : HyperbolicSurfaceModel m.surface.toRiemannSurface} (D₁ : OriginalFNRealization N₁ inc)
    (t₀₁ : OriginalFNMarkedTransport D₀ m D₁) (j : Fin (3 * g - 3)) :
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.mk m)
    ∃ (a : ℝ), a ≠ 0 ∧ ∃ δ : C(ℝ, TeichmullerSpace.{0, 0} R),
      δ 0 = TeichmullerSpace.mk m ∧
      ∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
        ((F x₀).1, Function.update (F x₀).2 j ((F x₀).2 j + a * t)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  obtain ⟨Γ, _hΓ, hp⟩ := N₁.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hAne, htA⟩ := (D₁.cuff j).exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hAne).mpr htA)
  obtain ⟨b, _, δ, _, hzero, hcoord, _, _⟩ :=
    OriginalFNRealization.exists_prescribed_angular_path_at_target R hg hgenus hA hAlt
      D₀ φ Θ hφ hΘ m D₁ t₀₁ hp j A Q s hs hAΓ hcov hQA
  refine ⟨_, ?_, δ, hzero, hcoord⟩
  apply mul_ne_zero
  · split_ifs <;> norm_num
  · exact (div_pos (mul_pos (by norm_num) Real.pi_pos) (D₁.cuff j).length_toReal_pos).ne'

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
