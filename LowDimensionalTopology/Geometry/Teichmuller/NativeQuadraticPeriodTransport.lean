/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticPeriodicDeck
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCyclicAxis

/-! Period lengths of transported cyclic quadratic geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


namespace PeriodicQuadratic

variable {X : Type} {p : ℍ → X}
local instance : ChartedSpace ℂ ℍ := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace

def period (Q : ℍ → ℂ → ℂ) (A : deck p) : ℝ≥0∞ := ⨅ z : ℍ, phiDistRS Q z (A • z)

theorem period_conjugate (Q : ℍ → ℂ → ℂ)
    (hi : ∀ (D : deck p) (x y : ℍ), phiDistRS Q (D • x) (D • y) = phiDistRS Q x y)
    (A B : deck p) : period Q (B * A * B⁻¹) = period Q A := by
  apply le_antisymm
  · refine le_iInf fun z => (iInf_le _ (B • z)).trans ?_
    rw [mul_smul, inv_smul_smul, mul_smul, hi]
  · refine le_iInf fun z => (iInf_le _ (B⁻¹ • z)).trans ?_
    rw [mul_smul, mul_smul, ← hi B (B⁻¹ • z) _, smul_inv_smul]

theorem map_double {z : ℍ} (A D : deck p) (T : ℍ ≃ₜ ℍ)
    (hT : ∀ w, D • T w = T (A • w)) (γ : Path z (A • z))
    (Q : ℍ → ℂ → ℂ)
    (h : IsPhiGeodesicRS Q ((γ.trans (γ.map A.val.continuous)).map T.continuous)) :
    let δ := (γ.map T.continuous).cast rfl (hT z)
    IsPhiGeodesicRS Q (δ.trans (δ.map D.val.continuous)) := by
  let δ := (γ.map T.continuous).cast rfl (hT z)
  have he : D • D • T z = T (A • A • z) := by rw [hT, hT]
  have hu : δ.trans (δ.map D.val.continuous) =
      ((γ.trans (γ.map A.val.continuous)).map T.continuous).cast rfl he := by
    apply Path.ext
    funext t
    simp only [Path.map_trans, Path.cast_coe, Path.trans_apply, Path.map_coe,
      Function.comp_apply, δ]
    split
    · rfl
    · exact hT _
  change IsPhiGeodesicRS Q (δ.trans (δ.map D.val.continuous))
  rw [hu]
  exact h


theorem transported_period
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      let Q := (qH : ℍ → ℂ → ℂ)
      ∀ (F : ℍ ≃ₜ ℍ),
      (∀ (j : ℤ) {a b : ℍ} (δ : Path a b), IsPhiGeodesicRS Q δ →
        NativePathHasNoPause δ → IsPhiGeodesicRS Q (δ.map (F ^ j).continuous)) →
      ∀ (A D : deck p) (j : ℤ), (∀ w, D • (F ^ j) w = (F ^ j) (A • w)) →
      ∀ {z : ℍ} (γ : Path z (A • z)), IsPhiGeodesicRS Q γ → NativePathHasNoPause γ →
        IsPhiGeodesicRS Q (γ.trans (γ.map A.val.continuous)) →
        phiLengthPath Q (γ.map (F ^ j).continuous) = period Q D ∧ period Q D < ⊤ := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  let Q := (qH : ℍ → ℂ → ℂ)
  dsimp only
  intro F hg A D j ht z γ h hn hd
  let δ := (γ.map (F ^ j).continuous).cast rfl (ht z)
  have hδ : IsNativeQuadraticLocalGeodesic Q δ :=
    ⟨hg j γ h hn, Or.inr (hn.map_homeomorph _)⟩
  have hc := map_double A D (F ^ j) ht γ Q
    (hg j _ hd (hn.trans (hn.map_homeomorph _)))
  have he := native_quadratic_localGeodesic_length_eq_distance R q hq hp δ hδ
  obtain ⟨η, hη, _⟩ := exists_native_lifted_finite_minimum R q hq hp
    ((F ^ j) z) (D • (F ^ j) z)
  have hf : phiLengthPath Q δ < ⊤ :=
    (native_quadratic_localGeodesic_isAllPathMinimum R q hq hp δ hδ η).trans_lt hη
  have hl : phiLengthPath Q δ = period Q D := by
    apply le_antisymm
    · exact le_iInf (native_quadratic_cyclicGeodesic_length_le_displacement R q hq hp
        (fun η => native_quadratic_localGeodesic_isAllPathMinimum R q hq hp η) D δ hf
        (hn.map_homeomorph _) hc)
    · rw [he]
      exact iInf_le _ _
  exact ⟨hl, hl ▸ hf⟩

end PeriodicQuadratic

end LowDimensionalTopology.Geometry.Teichmuller
