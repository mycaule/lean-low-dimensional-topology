module

public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedSelfDirectionalVariation
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticDirectionalVariation
public import LowDimensionalTopology.Geometry.Teichmuller.BoundedDirectionalRecurrence
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic

/-! Every positive-length path has an unbounded bilateral orbit under an actual normalized stretch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- An actual positive self-Teichmüller stretch cannot have a uniformly
bounded two-sided orbit of any original positive-length lifted path. -/
theorem uniformizedSelfTeichmuller_no_bounded_path_orbit
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k) (hk : 0 < k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p (F z) = f (p z))
        {a b : ℍ} (γ : Path a b), 0 < phiLengthPath (qH : ℍ → ℂ → ℂ) γ →
        ∀ C : ℝ≥0∞, C < ⊤ →
          (∀ j : ℤ, phiLengthPath (qH : ℍ → ℂ → ℂ) (γ.map (F ^ j).continuous) ≤ C) → False := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro F hF a b γ hpos C hC hbound
  let K : ℝ := (1 + k) / (1 - k)
  have hK : 0 < K := div_pos (by linarith [hf.k_nonneg]) (by linarith [hf.k_lt_one])
  have hK1 : 1 < K := (lt_div_iff₀ (by linarith [hf.k_lt_one])).mpr (by linarith)
  have hroot : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hroot1 : 1 < Real.sqrt K := by
    nlinarith [Real.sq_sqrt hK.le, Real.sqrt_nonneg K]
  let c (j : ℤ) (u : ℝ) : ℍ := (F ^ j) (γ.extend u)
  let H (j : ℤ) := quadraticHorizontalVariation ψ (fun u => (c j u : ℂ))
  let V (j : ℤ) := quadraticVerticalVariation ψ (fun u => (c j u : ℂ))
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt 2) * C
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC
  have hfinite (j : ℤ) :
      phiLengthPath (qH : ℍ → ℂ → ℂ) (γ.map (F ^ j).continuous) < ⊤ :=
    (hbound j).trans_lt hC
  have hLip (j : ℤ) : ∃ D : ℝ≥0,
      LipschitzOnWith D (fun u => (c j u : ℂ)) (Icc (0 : ℝ) 1) := by
    obtain ⟨D, hD⟩ := nativeH_lipschitz_of_length_lt_top
      (qH : ℍ → ℂ → ℂ) (γ.map (F ^ j).continuous) (hfinite j)
    exact ⟨D, hD⟩
  have hvarbound (j : ℤ) : H j ≤ B ∧ V j ≤ B := by
    obtain ⟨hH, hV, _⟩ := native_quadratic_variations_bounds R q hp
      (γ.map (F ^ j).continuous) (hfinite j)
    exact ⟨hH.trans (mul_le_mul' le_rfl (hbound j)),
      hV.trans (mul_le_mul' le_rfl (hbound j))⟩
  have hnext (j : ℤ) : (fun u => (F (c j u) : ℂ)) = (fun u => (c (j + 1) u : ℂ)) := by
    funext u
    dsimp only [c]
    rw [Int.add_comm j 1, zpow_add, zpow_one]
    rfl
  have hstep (j : ℤ) : H (j + 1) = ENNReal.ofReal (Real.sqrt K) * H j ∧
      V (j + 1) = (ENNReal.ofReal (Real.sqrt K))⁻¹ * V j := by
    have hLipF : ∃ D : ℝ≥0,
        LipschitzOnWith D (fun u => (F (c j u) : ℂ)) (Icc (0 : ℝ) 1) := by
      rw [hnext]
      exact hLip (j + 1)
    have hh := uniformizedSelfTeichmuller_directional_variations R q hf hp F hF
      (c j) (hLip j) hLipF
    dsimp only at hh
    rw [hnext, Real.sqrt_inv, ENNReal.ofReal_inv_of_pos hroot] at hh
    exact hh
  obtain ⟨hH0, hV0⟩ := ennreal_bounded_reciprocal_components_zero hroot1 H V hB
    (fun j => (hvarbound j).1) (fun j => (hvarbound j).2)
    (fun j => (hstep j).1) (fun j => (hstep j).2)
  have hHγ : quadraticHorizontalVariation ψ (fun u => (γ.extend u : ℂ)) = 0 := by
    simpa only [H, c, zpow_zero, Homeomorph.one_apply] using hH0
  have hVγ : quadraticVerticalVariation ψ (fun u => (γ.extend u : ℂ)) = 0 := by
    simpa only [V, c, zpow_zero, Homeomorph.one_apply] using hV0
  have he : γ.map (F ^ (0 : ℤ)).continuous = γ := by ext u; rfl
  have hfiniteγ := hfinite 0
  rw [he] at hfiniteγ
  have hlen := (native_quadratic_variations_bounds R q hp γ hfiniteγ).2.2
  rw [hHγ, hVγ, zero_add] at hlen
  exact (not_le_of_gt hpos) hlen

end LowDimensionalTopology.Geometry.Teichmuller
