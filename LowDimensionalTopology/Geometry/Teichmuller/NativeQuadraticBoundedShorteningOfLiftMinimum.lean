module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticUniformLiftDisplacement

/-!
# Bounded shortening from an actual fixed-lift global minimum

One constant works for every actual uniformization. The supplied original
path has finite native length, and its specified lift is assumed to minimize
the same coefficient integral against all fixed-endpoint upper-half-plane
competitors. These are explicit inputs. No local segment predicate is used
as a substitute for global minimality.

The original image length is the infimum over genuine monotone clocks; an
infinite image length is allowed. The proof reuses LiZhongQC's exact lifted
length and three-curve concatenation theorems.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

universe u

/-- A finite original path whose actual fixed lift is globally shortest
can be shortened by at most one constant under a self-map homotopic to the
identity. Both displayed lengths are the original invariant path lengths.
The finite-clock and fixed-lift minimum hypotheses remain explicit. -/
theorem native_quadratic_boundedShortening_of_fixedLiftMinimum
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X),
      ContinuousMap.Homotopic (f : C(X, X)) (ContinuousMap.id X) →
      ∃ M : ℝ, 0 < M ∧
        ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
          (p : UpperHalfPlane → X) (_hp : IsUniformization Γ p)
          (a b : X) (z₁ z₂ : UpperHalfPlane) (α : Path a b) (L : Path z₁ z₂),
          (∀ t, p (L t) = α t) →
          phiLengthPath (q : X → ℂ → ℂ) α < ⊤ →
          (∀ β : LRCurve, β.trace ⊆ upperHalf →
            Tendsto β.toFun (𝓝[>] 0) (𝓝 (z₁ : ℂ)) →
            Tendsto β.toFun (𝓝[<] 1) (𝓝 (z₂ : ℂ)) →
            (∫⁻ t in Ioo (0 : ℝ) 1,
              phiDensity (utm_liftQD (q : X → ℂ → ℂ) p) (L.extend t : ℂ) *
                ‖deriv (fun s : ℝ => (L.extend s : ℂ)) t‖ₑ) ≤
                  phiLength (utm_liftQD (q : X → ℂ → ℂ) p) β) →
          phiLengthPathInv (q : X → ℂ → ℂ) α ≤
            phiLengthPathInv (q : X → ℂ → ℂ) (α.map f.continuous) +
              ENNReal.ofReal M := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro f hhom
  obtain ⟨M, hM, hlifts⟩ := exists_native_quadratic_uniform_lift_displacement R q hq f hhom
  refine ⟨2 * M, mul_pos (by norm_num) hM, fun Γ p hp => ?_⟩
  obtain ⟨G, hG, hdisp⟩ := hlifts Γ p hp
  intro a b z₁ z₂ α L hL hfinite hminimum
  have hinv : phiLengthPathInv (q : X → ℂ → ℂ) α ≤
      phiLengthPath (q : X → ℂ → ℂ) α := by
    unfold phiLengthPathInv
    refine iInf_le_of_le id (iInf_le_of_le continuous_id
      (iInf_le_of_le rfl (iInf_le_of_le rfl (iInf_le_of_le monotone_id ?_))))
    simpa only [Path.reparam_id] using
      (le_rfl : phiLengthPath (q : X → ℂ → ℂ) α ≤ phiLengthPath (q : X → ℂ → ℂ) α)
  have hlengthα := (utm_length_lift q.property hp α L.toContinuousMap hL hfinite).2
  refine hinv.trans ?_
  unfold phiLengthPathInv
  simp only [ENNReal.iInf_add]
  refine le_iInf fun τ => le_iInf fun hτ => le_iInf fun hτ0 =>
    le_iInf fun hτ1 => le_iInf fun _hτmono => ?_
  let γ : Path (f a) (f b) := (α.map f.continuous).reparam τ hτ hτ0 hτ1
  change phiLengthPath (q : X → ℂ → ℂ) α ≤
    phiLengthPath (q : X → ℂ → ℂ) γ + ENNReal.ofReal (2 * M)
  by_cases hγtop : phiLengthPath (q : X → ℂ → ℂ) γ = ⊤
  · rw [hγtop, top_add]
    exact le_top
  · let A : C(unitInterval, UpperHalfPlane) := G.comp (L.toContinuousMap.comp ⟨τ, hτ⟩)
    have hAlift (t : unitInterval) : p (A t) = γ t := by
      change p (G (L (τ t))) = f (α (τ t))
      rw [hG, hL]
    have hA0 : A 0 = G z₁ := by
      change G (L (τ 0)) = G z₁
      rw [hτ0, L.source]
    have hA1 : A 1 = G z₂ := by
      change G (L (τ 1)) = G z₂
      rw [hτ1, L.target]
    obtain ⟨hLip, hlengthγ⟩ :=
      utm_length_lift q.property hp γ A hAlift (lt_top_iff_ne_top.mpr hγtop)
    let c₂ : ℝ → ℂ := fun t => (A (Set.projIcc 0 1 zero_le_one t) : ℂ)
    have hc₂H : c₂ '' Icc 0 1 ⊆ upperHalf := by
      rintro _ ⟨t, _ht, rfl⟩
      exact (A _).im_pos
    have hc₂0 : c₂ 0 = (G z₁ : ℂ) := by
      dsimp only [c₂]
      rw [Set.projIcc_left]
      change (A (0 : unitInterval) : ℂ) = (G z₁ : ℂ)
      exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) hA0
    have hc₂1 : c₂ 1 = (G z₂ : ℂ) := by
      dsimp only [c₂]
      rw [Set.projIcc_right]
      change (A (1 : unitInterval) : ℂ) = (G z₂ : ℂ)
      exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) hA1
    obtain ⟨c₁, hc₁0, hc₁1, hc₁H, hc₁Lip, hc₁bound⟩ := hdisp z₁
    obtain ⟨c₃, hc₃0, hc₃1, hc₃H, hc₃Lip, hc₃bound⟩ := hdisp z₂
    have h12 : c₁ 1 = c₂ 0 := hc₁1.trans hc₂0.symm
    have h23 : c₂ 1 = c₃ 1 := hc₂1.trans hc₃1.symm
    obtain ⟨β, hβH, hβ0, hβ1, hβlength⟩ :=
      utm_concat (utm_liftQD (q : X → ℂ → ℂ) p)
        hc₁Lip hLip hc₃Lip hc₁H hc₂H hc₃H h12 h23
    rw [hc₁0] at hβ0
    rw [hc₃0] at hβ1
    calc
      phiLengthPath (q : X → ℂ → ℂ) α =
          ∫⁻ t in Ioo (0 : ℝ) 1,
            phiDensity (utm_liftQD (q : X → ℂ → ℂ) p) (L.extend t : ℂ) *
              ‖deriv (fun s : ℝ => (L.extend s : ℂ)) t‖ₑ := hlengthα.symm
      _ ≤ phiLength (utm_liftQD (q : X → ℂ → ℂ) p) β := hminimum β hβH hβ0 hβ1
      _ ≤ _ := hβlength
      _ ≤ ENNReal.ofReal M + phiLengthPath (q : X → ℂ → ℂ) γ + ENNReal.ofReal M := by
        rw [hlengthγ]
        exact add_le_add (add_le_add hc₁bound le_rfl) hc₃bound
      _ = phiLengthPath (q : X → ℂ → ℂ) γ + ENNReal.ofReal (2 * M) := by
        rw [add_comm (ENNReal.ofReal M) (phiLengthPath (q : X → ℂ → ℂ) γ),
          add_assoc, ← ENNReal.ofReal_add hM.le hM.le, two_mul]

end LowDimensionalTopology.Geometry.Teichmuller
