module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticAxisSeamDistance
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticCyclicConcatenation
public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedTeichmullerSelfGeodesic

/-! Actual cyclic seams of a minimum-displacement lifted quadratic arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}

/-- Every literal increasing interval has unchanged lifted length under a deck map. -/
theorem native_quadratic_deck_lengthOn :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (A : deck p) {a b : ℍ} (γ : Path a b) (s t : unitInterval), s ≤ t →
        phiLengthOn (qH : ℍ → ℂ → ℂ) (γ.map A.val.continuous) (s : ℝ) (t : ℝ) =
          phiLengthOn (qH : ℍ → ℂ → ℂ) γ (s : ℝ) (t : ℝ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro A a b γ s t hst
  rcases hst.eq_or_lt with rfl | hst
  · rw [quadratic_lengthOn_self, quadratic_lengthOn_self]
  rw [← quadratic_subpath_length_eq (γ.map A.val.continuous) s t hst,
    ← quadratic_subpath_length_eq γ s t hst]
  let δ := γ.subpath s t
  let α := δ.map hp.1.continuous
  exact (native_lifted_quadratic_length_eq R q hp (δ.map A.val.continuous) α
    (fun u => deck.proj_smul A (δ u))).trans
      (native_lifted_quadratic_length_eq R q hp δ α (fun _ => rfl)).symm

/-- Deck maps preserve the native local geodesic condition in the original clock. -/
theorem native_quadratic_deck_isPhiGeodesic :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (A : deck p) {a b : ℍ} (γ : Path a b),
        IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) γ →
          IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) (γ.map A.val.continuous) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro A a b γ hgeo τ hτ
  obtain ⟨δ, hδ, hshort⟩ := hgeo τ hτ
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht h₁ h₂ h₃
  rw [native_quadratic_deck_lengthOn R q hp A γ ⟨s, hs⟩ ⟨t, ht⟩ h₂.le]
  change phiLengthOn (qH : ℍ → ℂ → ℂ) γ s t =
    phiDistRS (qH : ℍ → ℂ → ℂ) (A • γ.extend s) (A • γ.extend t)
  rw [native_quadratic_deck_invariant R q hp A]
  exact hshort s hs t ht h₁ h₂ h₃

/-- The genuine cyclic seam of a minimum-displacement segment is locally
shortest, including when its endpoint is a zero of the differential. -/
theorem native_quadratic_axis_double_isPhiGeodesic :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (A : deck p) (z : ℍ) (γ : Path z (A • z)),
        phiLengthPath (qH : ℍ → ℂ → ℂ) γ < ⊤ →
        (∀ η : Path z (A • z), phiLengthPath (qH : ℍ → ℂ → ℂ) γ ≤
          phiLengthPath (qH : ℍ → ℂ → ℂ) η) →
        (∀ w : ℍ, phiLengthPath (qH : ℍ → ℂ → ℂ) γ ≤
          phiDistRS (qH : ℍ → ℂ → ℂ) w (A • w)) →
        IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) (γ.trans (γ.map A.val.continuous)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro A z γ hfinite hmin haxis
  have hd (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      phiLengthOn (qH : ℍ → ℂ → ℂ) γ s t =
        phiDistRS (qH : ℍ → ℂ → ℂ) (γ.extend s) (γ.extend t) := by
    simpa only [γ.extend_apply hs, γ.extend_apply ht] using
      quadratic_finite_minimum_interval_eq_distance qH.property γ hfinite hmin ⟨s, hs⟩ ⟨t, ht⟩ hst
  refine isPhiGeodesicRS_trans_of_seam (qH : ℍ → ℂ → ℂ) γ (γ.map A.val.continuous)
    (fun s hs t ht hst => hd s t hs ht hst) ?_ (ε := 1 / 4) (by norm_num) ?_
  · intro s hs t ht hst
    rw [native_quadratic_deck_lengthOn R q hp A γ ⟨s, hs⟩ ⟨t, ht⟩ hst]
    change phiLengthOn (qH : ℍ → ℂ → ℂ) γ s t =
      phiDistRS (qH : ℍ → ℂ → ℂ) (A • γ.extend s) (A • γ.extend t)
    rw [native_quadratic_deck_invariant R q hp A]
    exact hd s t hs ht hst
  · intro s hs t ht h₁ h₂
    have hts : t ≤ s := by linarith
    have hh := native_quadratic_axis_seam_distance R q hp A z γ hfinite hmin haxis
      ⟨t, ht⟩ ⟨s, hs⟩ hts
    have hlen : phiLengthOn (qH : ℍ → ℂ → ℂ) (γ.map A.val.continuous) 0 t =
        phiLengthOn (qH : ℍ → ℂ → ℂ) γ 0 t := by
      simpa only [Set.Icc.coe_zero] using
        native_quadratic_deck_lengthOn R q hp A γ (0 : unitInterval) ⟨t, ht⟩ ht.1
    rw [hlen]
    rw [γ.extend_apply hs, Path.extend_apply _ ht]
    exact hh

end LowDimensionalTopology.Geometry.Teichmuller
