/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticPeriodTransport

/-! Uniform boundedness for a periodic circle and all positive and negative iterates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


open PeriodicQuadratic

private theorem bounded_of_periodic (n : ℕ) (hn : 0 < n) (d : ℤ → ℝ≥0∞)
    (hp : Function.Periodic d (n : ℤ)) (hf : ∀ j, d j < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ j, d j ≤ C := by
  let s := Finset.Ico (0 : ℤ) n
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hs : s.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, hn'⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image s d hs
  refine ⟨d j, hf j, fun k => ?_⟩
  have he := hp.zsmul (k / n) (k % n)
  rw [zsmul_eq_mul, Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at he
  rw [he]
  exact hj _ (Finset.mem_Ico.mpr ⟨Int.emod_nonneg k hn'.ne', Int.emod_lt_of_pos k hn'⟩)

/-- A return of one essential circle class gives a nonconstant, non-pausing
quadratic geodesic whose two-sided orbit has uniformly bounded length. -/
theorem native_quadratic_bounded_orbit_of_periodic_circle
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
      ∀ (f : X ≃ₜ X) (F : ℍ ≃ₜ ℍ), (∀ z, p (F z) = f (p z)) →
      (∀ (j : ℤ) {a b : ℍ} (δ : Path a b), IsPhiGeodesicRS Q δ →
        NativePathHasNoPause δ → IsPhiGeodesicRS Q (δ.map (F ^ j).continuous)) →
      ∀ (c : EssentialSimpleCircle X) (n : ℕ), 0 < n →
        ((ContinuousMap.ofClass (f ^ n)).comp c.1).Homotopic c.1 →
        ∃ (a b : ℍ) (γ : Path a b), IsPhiGeodesicRS Q γ ∧ NativePathHasNoPause γ ∧
          0 < phiLengthPath Q γ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
            ∀ j : ℤ, phiLengthPath Q (γ.map (F ^ j).continuous) ≤ C := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  let Q := (qH : ℍ → ℂ → ℂ)
  dsimp only
  intro f F hF hg c n hn hc
  have hFn (z : ℍ) : p ((F ^ n) z) = (f ^ n) (p z) := by
    simpa only [zpow_natCast] using lift_zpow f F hF n z
  obtain ⟨A, B, hA, hret⟩ := exists_period_deck hp (f ^ n) (F ^ n) hFn c hc
  obtain ⟨z, γ, _, hγ, hpos, hfin, hdist, hmin⟩ :=
    exists_native_quadratic_axis_segment R q hq hp A hA
  have hnγ : NativePathHasNoPause γ := by
    refine hγ.2.resolve_left fun he => hA ?_
    have hz : A.val z = z := γ.target.symm.trans ((he 1).trans γ.source)
    apply Subtype.ext
    exact Homeomorph.ext (congrFun (hp.1.eq_of_comp_eq A.val.continuous
      (1 : ℍ ≃ₜ ℍ).continuous A.property z hz))
  have hd := native_quadratic_axis_double_isPhiGeodesic R q hp A z γ hfin
    (native_quadratic_localGeodesic_isAllPathMinimum R q hq hp γ hγ)
    (fun w => hdist.le.trans (hmin w))
  let d (j : ℤ) := period Q (translate f F hF j A)
  have hdj (j : ℤ) : phiLengthPath Q (γ.map (F ^ j).continuous) = d j ∧ d j < ⊤ := by
    refine transported_period R q hq hp F hg A (translate f F hF j A) j ?_ γ hγ.1 hnγ hd
    intro w
    change (F ^ j) (A • ((F ^ j)⁻¹ ((F ^ j) w))) = _
    simp
  have hper : Function.Periodic d (n : ℤ) := by
    intro j
    dsimp only [d]
    rw [translate_period f F hF n A B hret]
    exact period_conjugate Q (native_quadratic_deck_invariant R q hp) _ _
  obtain ⟨C, hC, hle⟩ := bounded_of_periodic n hn d hper fun j => (hdj j).2
  exact ⟨_, _, γ, hγ.1, hnγ, hpos, C, hC, fun j => (hdj j).1.le.trans (hle j)⟩


end LowDimensionalTopology.Geometry.Teichmuller
