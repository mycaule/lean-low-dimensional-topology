/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalAngleBound
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticEmbeddedLoopCornerData
public import LowDimensionalTopology.Geometry.Teichmuller.UpperHalfRegularCornerPolygon
public import LowDimensionalTopology.Geometry.Teichmuller.ActualClosedChainPolygonCorners
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSubintervalRegularArcs
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticJordanExtraction

/-! No nonconstant native local quadratic geodesic returns to an earlier
original time. An actual embedded subloop supplies a finite genuine
quadratic polygon, with exactly one possible closing-corner exception.
The proved polygon theorem and local angle bound contradict each other. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology Real ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC
open LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- The original actual lifted local geodesic cannot be an embedded loop.
The finite polygon and its original corner traces are constructed here. -/
theorem native_quadratic_no_embedded_localGeodesic_loop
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
        InjOn γ (Ico (0 : unitInterval) 1) → False := by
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
  obtain ⟨n, τ, c, σ, hτ0, hτ1, hτ, hdata, hc, htrace⟩ :=
    native_quadratic_embedded_loop_corner_data R q hq hp a γ hgeo hinj
  have hJ : TauCeti.IsJordanCurve (⋃ j, c j '' Icc 0 1) := by
    have hh := actual_simple_subinterval_loop_isJordanCurve γ 0 1 zero_lt_one
      (γ.source.trans γ.target.symm) hinj
    have hh' := hh.image UpperHalfPlane.continuous_coe.continuousOn UpperHalfPlane.coe_injective.injOn
    rw [htrace]
    have hI : Icc (0 : unitInterval) 1 = univ := by
      ext u
      simp only [mem_Icc, mem_univ, iff_true]
      exact ⟨bot_le, le_top⟩
    simpa only [Set.image_image, Function.comp_def, hI] using hh'
  have hH : (⋃ j, c j '' Icc 0 1) ⊆ upperHalf := by
    rw [htrace]
    rintro z ⟨u, _, rfl⟩
    exact (γ u).im_pos
  obtain ⟨a₀, r, hr, hmap, P, _, hP⟩ :=
    exists_affine_phiPolygon_of_upperHalf_cornerLoop hc (fun i => (hdata i).1) hJ hH
  have hcorners := actual_closed_chain_follows_polygon_corners γ n τ c σ hdata P a₀ r hP
  let φ : ℂ → ℂ := fun w => (r : ℂ) ^ 2 * ψ (a₀ + (r : ℂ) * w)
  have hA : Differentiable ℂ (fun w : ℂ => a₀ + (r : ℂ) * w) := by fun_prop
  have hφ : DifferentiableOn ℂ φ unitDisc :=
    ((utm_liftQD_differentiableOn q.property hp).comp hA.differentiableOn hmap).const_mul _
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hφne : ∃ w ∈ unitDisc, φ w ≠ 0 := by
    refine ⟨P.side 0 (1 / 2), ?_, ?_⟩
    · apply P.closure_sub
      apply frontier_subset_closure
      rw [P.frontier_eq]
      exact mem_iUnion.mpr ⟨0, 1 / 2, Ioo_subset_Icc_self hhalf, rfl⟩
    · obtain ⟨θ, hθ⟩ := (P.side_straight 0).1
      exact (mul_ne_zero_iff.mp (hθ (1 / 2) hhalf).2.2.1).1
  let S : Set (Fin (n + 1)) := {j | ∃ m : ℕ,
    meromorphicOrderAt φ (P.vert j) = (m : ℤ) ∧ P.angle j < 2 * π / ((m : ℝ) + 2)}
  have hcount : 3 ≤ S.ncard := thm25_2_polygon hφ hφne P
  have hsub : S ⊆ ({0} : Set (Fin (n + 1))) := by
    intro j hj
    by_contra hj0
    have hjne : j ≠ 0 := hj0
    obtain ⟨m, hm, hsmall⟩ := hj
    have hlarge := quadraticGeodesicLocalAngleBound R q hq hp γ
      ⟨hgeo, Or.inr hclock⟩ a₀ r hr hmap (n + 1) P j 0 1 (hcorners j hjne) m hm
    exact not_lt_of_ge hlarge hsmall
  have hupper : S.ncard ≤ 1 := by
    simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub
  omega

/-- Every actual non-pausing local quadratic geodesic is injective, with
no global-minimum or polygon extraction assumption. -/
theorem native_quadratic_nonpausing_localGeodesic_injective
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ → NativePathHasNoPause γ →
        Function.Injective γ := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hgeo hclock
  by_contra hnot
  have hloc := native_quadratic_localGeodesic_isLocallyInjective R q hq hp γ hgeo hclock
  obtain ⟨s, t, hst, hclose, hinj⟩ :=
    exists_simple_subinterval_loop_of_locallyInjective γ.continuous hloc hnot
  let L : Path (γ s) (γ s) := (γ.subpath s t).cast rfl hclose
  have hLgeo : IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) L :=
    isPhiGeodesicRS_subpath_of_lt (qH : UpperHalfPlane → ℂ → ℂ) γ hgeo s t hst
  have hLi : InjOn L (Ico (0 : unitInterval) 1) := by
    intro u hu v hv heq
    have hmem (w : unitInterval) (hw : w < 1) : Icc.convexComb s t w ∈ Ico s t := by
      constructor
      · change (s : ℝ) ≤ (Icc.convexComb s t w : ℝ)
        rw [Icc.coe_convexComb]
        nlinarith [mul_nonneg w.property.1 (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst.le))]
      · change (Icc.convexComb s t w : ℝ) < (t : ℝ)
        rw [Icc.coe_convexComb]
        nlinarith [mul_pos (sub_pos.mpr (show (w : ℝ) < 1 from hw))
          (sub_pos.mpr (show (s : ℝ) < t from hst))]
    have hh := hinj (hmem u hu.2) (hmem v hv.2) heq
    have hh' := congrArg (fun z : unitInterval => (z : ℝ)) hh
    rw [Icc.coe_convexComb, Icc.coe_convexComb] at hh'
    apply Subtype.ext
    have hmul : ((t : ℝ) - s) * ((u : ℝ) - v) = 0 := by nlinarith only [hh']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (sub_pos.mpr (show (s : ℝ) < t from hst)).ne')
  exact native_quadratic_no_embedded_localGeodesic_loop R q hq hp (γ s) L hLgeo hLi

/-- The original finite-polygon extraction contract has no residual input:
its repeated nonconstant local-geodesic antecedent is impossible. -/
theorem quadraticGeodesicFinitePolygonExtraction_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (δ : Path a b),
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ →
        ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → δ.extend s = δ.extend t →
        (∃ u ∈ Icc s t, δ.extend u ≠ δ.extend s) →
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧
          MapsTo (fun w : ℂ => c + (r : ℂ) * w) unitDisc upperHalf ∧
          ∃ (n : ℕ) (hn : NeZero n),
            letI := hn
            ∃ (P : PhiPolygon (fun w => (r : ℂ) ^ 2 * ψ (c + (r : ℂ) * w)) n)
              (E : Finset (Fin n)),
              (fun w : ℂ => c + (r : ℂ) * w) '' frontier P.dom ⊆
                (fun u : ℝ => (δ.extend u : ℂ)) '' Icc s t ∧
              E.card ≤ 2 ∧
              ∀ j ∉ E, FollowsActualPolygonCorner δ s t c r P j := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hγ s t hs hst ht hclose hnon
  exfalso
  rcases hγ.2 with hconst | hclock
  · obtain ⟨u, _, hne⟩ := hnon
    exact hne ((hconst (projIcc 0 1 zero_le_one u)).trans
      (hconst (projIcc 0 1 zero_le_one s)).symm)
  · have hinj := native_quadratic_nonpausing_localGeodesic_injective R q hq hp γ hγ.1 hclock
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.le.trans ht⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst.le, ht⟩
    rw [γ.extend_apply hsI, γ.extend_apply htI] at hclose
    have heq := congrArg (fun u : unitInterval => (u : ℝ)) (hinj hclose)
    exact hst.ne heq

end LowDimensionalTopology.Geometry.Teichmuller
