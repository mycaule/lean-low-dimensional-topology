/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticBigonExclusionProof
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPathReversal

/-! The actual two original lifted local geodesics have equal traces.
An original excursion gives two embedded actual subarcs; their genuine
finite quadratic bigon was excluded without extraction assumptions.
This discharges the original bigon input with unchanged quantifiers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane
open Set
open scoped Topology Real ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC
open LowDimensionalTopology.Geometry.Auxiliary.Topology

private theorem actual_subpath_injective
    {Y : Type} [TopologicalSpace Y] {a b : Y} (γ : Path a b)
    (hi : Function.Injective γ) {s t : unitInterval} (hst : s ≠ t) :
    Function.Injective (γ.subpath s t) := by
  intro u v he
  have hh := congrArg (fun w : unitInterval => (w : ℝ)) (hi he)
  simp only [Icc.coe_convexComb] at hh
  have hp : ((t : ℝ) - s) * ((u : ℝ) - v) = 0 := by nlinarith only [hh]
  have hne : (t : ℝ) - s ≠ 0 := sub_ne_zero.mpr
    (fun he => hst (Subtype.ext he.symm))
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hne))

private theorem actual_bigon_false
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) α →
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) β →
        HasActualTwoPathBigon α β → False := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b α β hα hβ hbig
  obtain ⟨hαi, hβi, s, t, v, w, hst, hvw, hs, ht, hmiss⟩ := hbig
  let A := α.subpath s t
  let C : Path (α s) (α t) := (β.subpath v w).cast hs ht
  let B := C.symm
  have hAi : Function.Injective A := actual_subpath_injective α hαi hst.ne
  have hCi : Function.Injective C := actual_subpath_injective β hβi hvw
  have hBi : Function.Injective B := by
    intro u z huz
    exact unitInterval.symm_bijective.injective (hCi huz)
  have hAgeo : IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) A :=
    isPhiGeodesicRS_subpath_of_lt (qH : UpperHalfPlane → ℂ → ℂ) α hα s t hst
  have hβsub : IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) (β.subpath v w) := by
    rcases lt_or_gt_of_ne hvw with hvw | hwv
    · exact isPhiGeodesicRS_subpath_of_lt (qH : UpperHalfPlane → ℂ → ℂ) β hβ v w hvw
    · rw [← Path.symm_subpath β w v]
      exact isPhiGeodesicRS_symm (qH : UpperHalfPlane → ℂ → ℂ)
        (isPhiGeodesicRS_subpath_of_lt (qH : UpperHalfPlane → ℂ → ℂ) β hβ w v hwv)
  have hCgeo : IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) C := hβsub
  have hBgeo : IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) B :=
    isPhiGeodesicRS_symm (qH : UpperHalfPlane → ℂ → ℂ) hCgeo
  have hArange : range A = α '' Icc s t := Path.range_subpath_of_le α s t hst.le
  have hBrange : range B = β '' uIcc v w := (Path.symm_range C).trans (Path.range_subpath β v w)
  have hinter : range A ∩ range B = {α s, α t} := by
    rw [hArange, hBrange]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, z, hz, he⟩
      by_cases hxs : x = s
      · exact Or.inl (congrArg α hxs)
      by_cases hxt : x = t
      · exact Or.inr (congrArg α hxt)
      have hx' : x ∈ Ioo s t :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxs), lt_of_le_of_ne hx.2 hxt⟩
      exact (hmiss x hx' ⟨z, he⟩).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨s, left_mem_Icc.mpr hst.le, rfl⟩, ⟨v, left_mem_uIcc, hs.symm⟩⟩
      · exact ⟨⟨t, right_mem_Icc.mpr hst.le, rfl⟩, ⟨w, right_mem_uIcc, ht.symm⟩⟩
  exact native_quadratic_no_twoArc_localGeodesic_bigon R q hq hp A B hAgeo hBgeo hAi hBi hinter

/-- The original native lifted local geodesics have the same full actual
trace, without either finite-geometry input as a hypothesis. -/
theorem native_quadratic_geodesic_range_eq_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) α →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) β →
        range α = range β := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b α β hab hα hβ
  have hαclock : NativePathHasNoPause α := hα.2.resolve_left (by
    intro hc
    exact hab (α.source.symm.trans ((hc 1).symm.trans α.target)))
  have hβclock : NativePathHasNoPause β := hβ.2.resolve_left (by
    intro hc
    exact hab (β.source.symm.trans ((hc 1).symm.trans β.target)))
  have hαi := native_quadratic_nonpausing_localGeodesic_injective R q hq hp α hα.1 hαclock
  have hβi := native_quadratic_nonpausing_localGeodesic_injective R q hq hp β hβ.1 hβclock
  by_contra hne
  have hαloc := native_quadratic_localGeodesic_isLocallyInjective R q hq hp α hα.1 hαclock
  have hβloc := native_quadratic_localGeodesic_isLocallyInjective R q hq hp β hβ.1 hβclock
  rcases actual_twoPath_jordan_extraction α β hαloc hβloc hne with hloop | hloop | hbig | hbig
  · obtain ⟨s, t, hst, hclose, _⟩ := hloop
    exact hst.ne (hαi hclose)
  · obtain ⟨s, t, hst, hclose, _⟩ := hloop
    exact hst.ne (hβi hclose)
  · exact actual_bigon_false R q hq hp α β hα.1 hβ.1 hbig
  · exact actual_bigon_false R q hq hp β α hβ.1 hα.1 hbig

/-- The precise original extraction input has no remaining
premise: distinct original local-geodesic traces have been excluded using
the actual finite bigon construction and original corner traces. -/
theorem quadraticGeodesicBigonExtraction_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : ℍ} (α β : Path a b), a ≠ b →
        IsNativeQuadraticLocalGeodesic (qH : ℍ → ℂ → ℂ) α →
        IsNativeQuadraticLocalGeodesic (qH : ℍ → ℂ → ℂ) β →
        Set.range α ≠ Set.range β →
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧
          MapsTo (fun w : ℂ => c + (r : ℂ) * w) unitDisc upperHalf ∧
          ∃ (n : ℕ) (hn : NeZero n),
            letI := hn
            ∃ (P : PhiPolygon (fun w => (r : ℂ) ^ 2 * ψ (c + (r : ℂ) * w)) n)
              (E : Finset (Fin n)),
              (fun w : ℂ => c + (r : ℂ) * w) '' frontier P.dom ⊆
                Set.range (fun u : unitInterval => (α u : ℂ)) ∪
                  Set.range (fun u : unitInterval => (β u : ℂ)) ∧
              E.card ≤ 2 ∧
              ∀ j ∉ E,
                FollowsActualPolygonCorner α 0 1 c r P j ∨
                  FollowsActualPolygonCorner β 0 1 c r P j := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b α β hab hα hβ hne
  exact (hne (native_quadratic_geodesic_range_eq_proved R q hq hp α β hab hα hβ)).elim

end LowDimensionalTopology.Geometry.Teichmuller
