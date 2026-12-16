module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroFreeSmooth
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumZeroSubdivision
public import LowDimensionalTopology.Geometry.Teichmuller.NativePathIntervalFibers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic

/-!
# The original source-smooth normalization of a finite quadratic minimum

The accepted normalization retains the original continuous monotone clock.
Its actual finite zero cuts supply zero-free-interior subpaths. The same
original minimum on each such subpath gives an embedded smooth path with
the identical trace. Finite gluing supplies the smooth carrier, and composing
its actual clock with the first clock proves the original registered statement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Topology ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The complete original source-smooth proposition for an actual finite
minimum, including its original continuous monotone reparametrization. -/
theorem quadraticGeodesicSourceSmoothTrace
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : ℍ} (γ : Path a b), a ≠ b →
        phiLengthPath (qH : ℍ → ℂ → ℂ) γ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : ℍ → ℂ → ℂ) γ ≤
          phiLengthPath (qH : ℍ → ℂ → ℂ) η) →
        ∃ δ : Path a b,
          HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
          NativePathHasNoPause δ ∧
          ∃ (σ : unitInterval → unitInterval) (hσ : Continuous σ)
            (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1),
            Monotone σ ∧ γ = δ.reparam σ hσ hσ0 hσ1 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hab hfinite hmin
  obtain ⟨κ, _K, hκclock, hκi, _hκzeros, _hκLip, hlength, hκmin,
      _hκgeo, _hκrange, σ₀, hσ₀, hσ₀0, hσ₀1, hσ₀mono, hγeq⟩ :=
    normalize_native_finite_minimum_finite_zero_times R q hq hp γ hab hfinite hmin
  have hκfinite : phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) κ < ⊤ :=
    hlength.symm.trans_lt hfinite
  obtain ⟨n, τ, hτ0, hτ1, hτ, _hzeroCuts, hregular⟩ :=
    native_quadratic_nonpausing_minimum_zero_subdivision
      R q hq hp κ hκfinite hκmin hκclock
  cases n with
  | zero =>
      have hlast : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
      have h01 : (0 : unitInterval) = 1 := hτ0.symm.trans (by simpa only [hlast] using hτ1)
      have hreal : (0 : ℝ) = 1 := congrArg (fun u : unitInterval => (u : ℝ)) h01
      norm_num at hreal
  | succ n =>
      have hpiece (i : Fin (n + 1)) :
          ∃ F : Path (κ (τ i.castSucc)) (κ (τ i.succ)),
            HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface F ∧
            Function.Injective F ∧ Set.range F = κ '' Icc (τ i.castSucc) (τ i.succ) := by
        let s := τ i.castSucc
        let t := τ i.succ
        have hst : s < t := hτ (by change i.val < i.val + 1; omega)
        let P := κ.subpath s t
        obtain ⟨hPfinite, hPmin⟩ := quadratic_finite_minimum_subpath
          κ hκfinite hκmin s t hst
        have hPclock : NativePathHasNoPause P := hκclock.subpath s t hst
        have hPfree (u : unitInterval) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
            ψ (P u : ℂ) ≠ 0 := by
          let v := Icc.convexComb s t u
          have hsv : s < v := by
            change (s : ℝ) < (v : ℝ)
            dsimp only [v]
            rw [Icc.coe_convexComb]
            have hpos := mul_pos hu0 (sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst))
            nlinarith only [hpos]
          have hvt : v < t := by
            change (v : ℝ) < (t : ℝ)
            dsimp only [v]
            rw [Icc.coe_convexComb]
            have hpos := mul_pos (sub_pos.mpr hu1)
              (sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst))
            nlinarith only [hpos]
          exact hregular i v ⟨hsv, hvt⟩
        obtain ⟨F, hFsm, hFi, hFrange⟩ :=
          native_quadratic_minimum_zero_free_smooth_path
            R q hq hp P hPfinite hPmin hPclock hPfree
        exact ⟨F, hFsm, hFi, hFrange.trans (Path.range_subpath_of_le κ s t hst.le)⟩
      choose F hFsm hFi hFrange using hpiece
      obtain ⟨δ, hδsm, hδclock, ρ, hρ, hρ0, hρ1, hρmono, hκeq⟩ :=
        native_smooth_trace_of_finite_same_trace_arcs κ hκi n τ hτ hτ0 hτ1 F
          (fun i => ⟨hFsm i, hFi i, hFrange i⟩)
      let σ : unitInterval → unitInterval := ρ ∘ σ₀
      have hσ : Continuous σ := hρ.comp hσ₀
      have hσ0 : σ 0 = 0 := by change ρ (σ₀ 0) = 0; rw [hσ₀0, hρ0]
      have hσ1 : σ 1 = 1 := by change ρ (σ₀ 1) = 1; rw [hσ₀1, hρ1]
      have hσmono : Monotone σ := hρmono.comp hσ₀mono
      refine ⟨δ, hδsm, hδclock, σ, hσ, hσ0, hσ1, hσmono, ?_⟩
      apply Path.ext
      funext u
      have hfirst : γ u = κ (σ₀ u) := congrArg (fun L : Path a b => L u) hγeq
      have hsecond : κ (σ₀ u) = δ (ρ (σ₀ u)) :=
        congrArg (fun L : Path a b => L (σ₀ u)) hκeq
      exact hfirst.trans hsecond

end LowDimensionalTopology.Geometry.Teichmuller
