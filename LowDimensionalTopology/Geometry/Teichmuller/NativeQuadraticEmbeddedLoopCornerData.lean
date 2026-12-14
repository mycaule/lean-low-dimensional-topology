/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularClosedChain

/-! Actual finite corner-loop data of an embedded local-geodesic loop.
Every original internal corner and the physical closing join are proved
non-cuspidal from the same differential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Complex
open scoped Topology ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

open scoped Fin.CommRing in
/-- An actual embedded closed local quadratic geodesic yields a full
regular corner loop and exact increasing original side clocks. -/
theorem native_quadratic_embedded_loop_corner_data
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (a : UpperHalfPlane) (γ : Path a a),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ →
        InjOn γ (Ico (0 : unitInterval) 1) →
        ∃ (n : ℕ) (τ : Fin (n + 2) → unitInterval)
          (c : Fin (n + 1) → ℝ → ℂ) (σ : Fin (n + 1) → unitInterval → unitInterval),
          τ 0 = 0 ∧ τ (Fin.last (n + 1)) = 1 ∧ StrictMono τ ∧
          (∀ i, IsRegularQuadraticArc ψ (c i) ∧ Continuous (σ i) ∧ StrictMono (σ i) ∧
            σ i 0 = τ i.castSucc ∧ σ i 1 = τ i.succ ∧
            ∀ u : unitInterval, c i (u : ℝ) = (γ (σ i u) : ℂ)) ∧
          b2_IsCornerLoop c ∧
          (⋃ j, c j '' Icc 0 1) = (fun u : unitInterval => (γ u : ℂ)) '' univ := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a γ hgeo hinj
  have hclock := nativePathHasNoPause_of_injOn_Ico γ hinj
  obtain ⟨n, τ, hτ0, hτ1, hτ, hside⟩ :=
    native_quadratic_localGeodesic_polygon_subdivision R q hq hp γ hgeo hclock
  change ∀ i : Fin (n + 1), ∃ c σ, IsRegularQuadraticArc ψ c ∧ Continuous σ ∧ StrictMono σ ∧
    σ 0 = τ i.castSucc ∧ σ 1 = τ i.succ ∧
    ∀ u : unitInterval, c (u : ℝ) = (γ (σ u) : ℂ) at hside
  choose c σ hreg hcont hmono hstart hend hpoint using hside
  have hdata (i : Fin (n + 1)) :
      IsRegularQuadraticArc ψ (c i) ∧ Continuous (σ i) ∧ StrictMono (σ i) ∧
      σ i 0 = τ i.castSucc ∧ σ i 1 = τ i.succ ∧
      ∀ u : unitInterval, c i (u : ℝ) = (γ (σ i u) : ℂ) :=
    ⟨hreg i, hcont i, hmono i, hstart i, hend i, hpoint i⟩
  obtain ⟨hconnect, hsimple, htrace⟩ :=
    actual_regular_closed_chain_geometry γ hinj n τ hτ0 hτ1 hτ c σ hdata
  have hN : 2 ≤ n + 1 := by
    by_contra hnot
    have hn : n = 0 := by omega
    subst n
    have heq := hconnect 0
    have hidx : (0 : Fin 1) + 1 = 0 := Fin.eq_zero _
    rw [hidx] at heq
    exact one_ne_zero ((hreg 0).2.1 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ heq)
  have hslit : ∀ j : Fin (n + 1),
      derivWithin (c j) (Icc 0 1) 0 / derivWithin (c (j - 1)) (Icc 0 1) 1 ∈ slitPlane := by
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
    have hjoin : c (j - 1) 1 = c j 0 := by
      simpa only [sub_add_cancel] using hconnect (j - 1)
    have hpL : c (j - 1) 1 = (γ (σ (j - 1) 1) : ℂ) := by simpa using hpoint (j - 1) 1
    have hpR : c j 0 = (γ (σ j 0) : ℂ) := by simpa using hpoint j 0
    have hγjoin : γ (σ (j - 1) 1) = γ (σ j 0) :=
      UpperHalfPlane.coe_injective (hpL.symm.trans (hjoin.trans hpR))
    exact native_quadratic_two_actual_sides_join_no_cusp R q hq hp γ γ
      hgeo hclock hgeo hclock (c (j - 1)) (c j) (hreg (j - 1)) (hreg j)
      (σ (j - 1)) (σ j) (hcont (j - 1)) (hcont j) (hmono (j - 1)) (hmono j)
      (hpoint (j - 1)) (hpoint j) hγjoin hdis
  refine ⟨n, τ, c, σ, hτ0, hτ1, hτ, hdata, ?_, htrace⟩
  exact ⟨fun j => (hreg j).1.of_le (by simp), fun j => (hreg j).2.2.1,
    hconnect, hsimple, hslit⟩

end LowDimensionalTopology.Geometry.Teichmuller
