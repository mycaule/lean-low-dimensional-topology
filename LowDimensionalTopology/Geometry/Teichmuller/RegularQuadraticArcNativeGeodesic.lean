/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticThetaArcGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularQuadraticArc
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticActualJoinNoCusp

/-! A true regular quadratic side, with its actual coefficient and trace,
is itself an injective native local geodesic. Therefore disjoint adjacent
true sides have no cusp even when their finite chain passes through joins
of two different original local geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Complex
open scoped Topology ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The actual regular side itself is an embedded native local geodesic
with exactly its original smooth parameter and full actual trace. -/
theorem regularQuadraticArc_native_localGeodesic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ c : ℝ → ℂ, IsRegularQuadraticArc ψ c →
        (∀ u ∈ Icc (0 : ℝ) 1, 0 < (c u).im) →
        ∃ (a b : UpperHalfPlane) (γ : Path a b), Function.Injective γ ∧
          IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ ∧
          ∀ u : unitInterval, (γ u : ℂ) = c (u : ℝ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro c hc hH
  let a : UpperHalfPlane := ⟨c 0, hH 0 ⟨le_rfl, zero_le_one⟩⟩
  let b : UpperHalfPlane := ⟨c 1, hH 1 ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨γ, hsm, hinj, hpoint⟩ := exists_native_piecewiseSmooth_path_of_complex_arc
    (a := a) (b := b) hc.1 hc.2.1 rfl rfl hH
  obtain ⟨θ, hθ⟩ := hc.2.2.2
  have hhorizontal : IsHorizontalArc (fun z => Complex.exp (-(θ : ℂ) * I) * ψ z)
      (fun t : ℝ => (γ.extend t : ℂ)) 0 1 := by
    intro t ht
    have heq : (fun u : ℝ => (γ.extend u : ℂ)) =ᶠ[𝓝 t] c := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact (congrArg UpperHalfPlane.coe (γ.extend_apply hu)).trans (hpoint ⟨u, hu⟩)
    obtain ⟨hcd, hdn, hψn, hphase⟩ := hθ t ht
    have hdγ := heq.differentiableAt_iff.mpr hcd
    have hdEq := heq.deriv_eq
    have hpEq := heq.self_of_nhds
    rw [hpEq, hdEq]
    refine ⟨hdγ, hdn, ?_, ?_, ?_⟩
    · exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero_iff.mp hψn).1
    · have him := (Complex.arg_eq_zero_iff.mp hphase).2
      convert him using 1
      congr 1
      dsimp only [ψ]
      ring
    · have hnonneg := (Complex.arg_eq_zero_iff.mp hphase).1
      have him := (Complex.arg_eq_zero_iff.mp hphase).2
      have hprodne : ψ (c t) * deriv c t ^ 2 * Complex.exp (-(θ : ℂ) * I) ≠ 0 :=
        mul_ne_zero hψn (Complex.exp_ne_zero _)
      have hpos : 0 < (ψ (c t) * deriv c t ^ 2 * Complex.exp (-(θ : ℂ) * I)).re := by
        apply lt_of_le_of_ne hnonneg
        intro he
        exact hprodne (Complex.ext he.symm him)
      convert hpos using 1
      congr 1
      dsimp only [ψ]
      ring
  have hgeo := native_smooth_thetaArc_isPhiGeodesic R q hq hp γ θ hsm hhorizontal
  exact ⟨a, b, γ, hinj, hgeo.1, hpoint⟩

open scoped Fin.CommRing in
/-- An actual finite simple closed chain of regular straight quadratic
sides has no cuspidal joins, including its original closing joins. -/
theorem regularQuadraticArc_closed_chain_isCornerLoop
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (n : ℕ) (c : Fin (n + 1) → ℝ → ℂ),
        (∀ j, IsRegularQuadraticArc ψ (c j)) →
        (∀ j, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (c j u).im) →
        (∀ j, c j 1 = c (j + 1) 0) →
        (∀ i j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
          c i s = c j t → i = j ∧ s = t) → b2_IsCornerLoop c := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro n c hreg hH hconnect hsimple
  have hN : 2 ≤ n + 1 := by
    by_contra hnot
    have hn : n = 0 := by omega
    subst n
    have hh := hconnect 0
    rw [show (0 : Fin 1) + 1 = 0 from Fin.eq_zero _] at hh
    exact one_ne_zero ((hreg 0).2.1 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hh)
  choose a b γ hinj hgeo hpoint using fun j =>
    regularQuadraticArc_native_localGeodesic R q hq hp (c j) (hreg j) (hH j)
  refine ⟨fun j => (hreg j).1.of_le (by simp), fun j => (hreg j).2.2.1,
    hconnect, hsimple, ?_⟩
  intro j
  have hjne : j - 1 ≠ j := by
    intro hh
    have hone : (1 : Fin (n + 1)) = 0 := sub_eq_self.mp hh
    have hh := Fin.one_eq_zero_iff.mp hone
    omega
  have hdis : Disjoint (c (j - 1) '' Ioo (0 : ℝ) 1) (c j '' Ioo (0 : ℝ) 1) := by
    apply disjoint_left.mpr
    rintro z ⟨s, hs, hsz⟩ ⟨t, ht, htz⟩
    exact hjne (hsimple (j - 1) j s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩
      (hsz.trans htz.symm)).1
  have hcjoin : c (j - 1) 1 = c j 0 := by simpa only [sub_add_cancel] using hconnect (j - 1)
  have hγjoin : γ (j - 1) 1 = γ j 0 := by
    apply UpperHalfPlane.coe_injective
    simpa using (hpoint (j - 1) 1).trans (hcjoin.trans (hpoint j 0).symm)
  exact native_quadratic_two_actual_sides_join_no_cusp R q hq hp (γ (j - 1)) (γ j)
    (hgeo (j - 1)) (nativePathHasNoPause_of_injective _ (hinj (j - 1)))
    (hgeo j) (nativePathHasNoPause_of_injective _ (hinj j)) (c (j - 1)) (c j)
    (hreg (j - 1)) (hreg j) id id continuous_id continuous_id strictMono_id strictMono_id
    (fun u => (hpoint (j - 1) u).symm) (fun u => (hpoint j u).symm) hγjoin hdis

end LowDimensionalTopology.Geometry.Teichmuller
