/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticSegmentRectifiable
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticProjectionDistance
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticUnitRotationLength
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticBoundedShorteningOfLiftMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegments
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGlobalMinimizer
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticUpperHalfDistance
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticL1Norm

/-! Bounded shortening on arbitrary-clock lifted segments. The Euclidean
length clock is an increasing homeomorphism. Rotation changes neither
the original nor the lifted density. The same comparison constant is
chosen before the uniformization, segment and direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open QuadraticArc

variable {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}

/-- The projection of a Lipschitz representative has finite original length. -/
theorem projection_quadratic_length_finite :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      ∀ {a b : ℍ} (L : Path a b) {K : ℝ≥0},
        LipschitzOnWith K (fun u : ℝ => (L.extend u : ℂ)) (Icc 0 1) →
          phiLengthPath (q : X → ℂ → ℂ) (L.map hp.1.continuous) < ⊤ := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  intro a b L K hK
  refine (actualUniformizingProjection_pathLength_le R.toRiemannSurface q hp L).trans_lt ?_
  change phiLengthOn (qH : ℍ → ℂ → ℂ) L 0 1 < ⊤
  rw [liftedQuadraticLengthOn_eq_integral_of_lipschitz R.toRiemannSurface q hp
    a b L 0 1 le_rfl zero_lt_one le_rfl ⟨K, hK⟩]
  let d := fun u : ℝ => (L.extend u : ℂ)
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  have hc : ContinuousOn (fun u : ℝ => Real.sqrt ‖ψ (d u)‖) (Icc 0 1) :=
    (((utm_liftQD_differentiableOn q.property hp).continuousOn.comp
      (UpperHalfPlane.continuous_coe.comp L.continuous_extend).continuousOn
      (fun u _ => (L.extend u).im_pos)).norm).sqrt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine lt_of_le_of_lt (b := ∫⁻ _u in Ioo (0 : ℝ) 1, ENNReal.ofReal (C * K)) ?_ ?_
  · refine setLIntegral_mono measurable_const fun u hu => ?_
    have hd : ‖deriv d u‖ ≤ K := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hu.1 hu.2) hK
    have hu' := hC (mem_image_of_mem _ (Ioo_subset_Icc_self hu))
    rw [phiDensity, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul hu' hd (norm_nonneg _) ((Real.sqrt_nonneg _).trans hu'))
  · rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The lifted shortestness comparison can use a different unit rotation
for each arc. The comparison itself concerns the unrotated length. -/
theorem minimum_after_rotation {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ upperHalf)
    (hne : ∃ z ∈ upperHalf, ψ z ≠ 0)
    {a b : ℍ} (L : Path a b) (c : ℂ) (hc : ‖c‖ = 1)
    (hhor : IsHorizontalArc (fun z => c * ψ z) (fun u => (L.extend u : ℂ)) 0 1)
    (β : LRCurve) (hβ : β.trace ⊆ upperHalf)
    (h0 : Tendsto β.toFun (𝓝[>] 0) (𝓝 (a : ℂ)))
    (h1 : Tendsto β.toFun (𝓝[<] 1) (𝓝 (b : ℂ))) :
    (∫⁻ u in Ioo (0 : ℝ) 1, phiDensity ψ (L.extend u : ℂ) *
      ‖deriv (fun v : ℝ => (L.extend v : ℂ)) u‖ₑ) ≤ phiLength ψ β := by
  obtain ⟨z, hz, hz'⟩ := hne
  let d := fun u : ℝ => (L.extend u : ℂ)
  have hdc : ContinuousOn d (Icc 0 1) :=
    (UpperHalfPlane.continuous_coe.comp L.continuous_extend).continuousOn
  have hdH : d '' Icc (0 : ℝ) 1 ⊆ upperHalf := by
    rintro _ ⟨u, _, rfl⟩
    exact (L.extend u).im_pos
  have hrot := utm_arc_shortest_upperHalf (hψ.const_mul c)
    ⟨z, hz, mul_ne_zero (norm_ne_zero_iff.mp (hc ▸ one_ne_zero)) hz'⟩ zero_lt_one
    hhor hdc hdH β hβ (by simpa only [d, L.extend_zero] using h0)
      (by simpa only [d, L.extend_one] using h1)
  have he : phiDensity (fun z => c * ψ z) = phiDensity ψ := by
    funext w
    simp only [phiDensity, norm_mul, hc, one_mul]
  unfold phiLength at *
  rw [he] at hrot
  exact hrot

universe u

/-- The registered inequality for the original invariant lengths. In fact
the map only needs to be a homeomorphism homotopic to the identity. -/
theorem quadraticSegmentBoundedShortening_proved :
    ∀ (X : Type u) [TopologicalSpace X] (R : ClosedRiemannSurface X) (g : ℕ),
      2 ≤ g → R.HasGenus g →
      ∀ q : HolomorphicQuadraticDifferential R.toRiemannAtlas, q ≠ 0 →
      letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      ∀ h : X ≃ₜ X, IsQCRS h →
        ContinuousMap.Homotopic (h : C(X, X)) (ContinuousMap.id X) →
        ∃ M : ℝ, 0 < M ∧
          ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
            (p : UpperHalfPlane → X) (hp : IsUniformization Γ p),
            let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
              (utm_liftQD_differentiableOn q.property hp)
            ∀ (a b : X) (z₁ z₂ : UpperHalfPlane) (α : Path a b) (L : Path z₁ z₂),
              (∀ t, p (L t) = α t) →
              IsQuadraticSegment upperHalfNativeSurface qH (L : C(unitInterval, UpperHalfPlane)) →
              phiLengthPathInv (q : X → ℂ → ℂ) α ≤
                phiLengthPathInv (q : X → ℂ → ℂ) (α.map h.continuous) + ENNReal.ofReal M := by
  intro Y _ S _g _hg _hgenus Q hQ
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  let := S.connectedSpace
  let := S.t2Space
  intro f _hf hhom
  obtain ⟨M, hM, hshort⟩ :=
    native_quadratic_boundedShortening_of_fixedLiftMinimum S Q hQ f hhom
  refine ⟨M, hM, ?_⟩
  intro G P hP
  dsimp only
  intro x y a b α L hL hSeg
  obtain ⟨e, he, h0, h1, c, K, hc, hK, hhor⟩ := normalize_segment S Q hQ hP L hSeg
  let δ := L.reparam e e.continuous h0 h1
  let σ := α.reparam e e.continuous h0 h1
  apply (native_quadratic_shortening_iff_reparam_homeomorph S.toRiemannSurface Q
    e he.monotone h0 h1 α (ContinuousMap.ofClass f) M).mp
  have hδ (t : unitInterval) : P (δ t) = σ t := hL (e t)
  have hfin : phiLengthPath (Q : Y → ℂ → ℂ) σ < ⊤ := by
    have hs : P a = x := by simpa only [δ.source, σ.source] using hδ 0
    have ht : P b = y := by simpa only [δ.target, σ.target] using hδ 1
    have hmap : σ = (δ.map hP.1.continuous).cast hs.symm ht.symm := by
      apply Path.ext
      funext t
      exact (hδ t).symm
    rw [hmap]
    exact projection_quadratic_length_finite S Q hP δ hK
  exact hshort G P hP x y a b σ δ hδ hfin
    (minimum_after_rotation (utm_liftQD_differentiableOn Q.property hP)
      (utm_liftQD_ne Q.property (fun h => hQ (Subtype.ext h)) hP) δ c hc hhor)

end LowDimensionalTopology.Geometry.Teichmuller
