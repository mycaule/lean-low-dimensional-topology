/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLoopExclusionProof
public import LowDimensionalTopology.Geometry.Teichmuller.ActualTwoPathRegularCover
public import LowDimensionalTopology.Geometry.Teichmuller.RegularQuadraticArcNativeGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.ActualClosedChainHalfCorners
public import LowDimensionalTopology.Geometry.Teichmuller.ActualPolygonCornerConcatenation

/-! Two actual embedded native local geodesics cannot bound a genuine
bigon. Their literal concatenation gives a finite genuine quadratic
polygon; every non-joining corner is followed by one of the two original
arcs. There are at most two physical joining vertices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology Real ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller
open LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- Actual embedded local quadratic geodesics with exactly their two
endpoints in common cannot form a bigon. The original polygon, affine
coordinates, exact side clocks and corner traces are constructed here. -/
theorem native_quadratic_no_twoArc_localGeodesic_bigon
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (A : Path a b) (B : Path b a),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) A →
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) B →
        Function.Injective A → Function.Injective B →
        range A ∩ range B = {a, b} → False := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b A B hAgeo hBgeo hAi hBi hinter
  have hAclock := nativePathHasNoPause_of_injective A hAi
  have hBclock := nativePathHasNoPause_of_injective B hBi
  have hAcov := native_quadratic_localGeodesic_polygon_cover R q hq hp A hAgeo hAclock
  have hBcov := native_quadratic_localGeodesic_polygon_cover R q hq hp B hBgeo hBclock
  let L := A.trans B
  have hLi : InjOn L (Ico (0 : unitInterval) 1) := twoPath_trans_injOn_Ico A B hAi hBi hinter
  have hcover := twoPath_finite_actual_regular_cover A B hAcov hBcov
  obtain ⟨n, τ, hτ0, hτ1, hτ, hside⟩ := hcover.subdivision zero_lt_one
  change ∀ i : Fin (n + 1), ∃ c σ, IsRegularQuadraticArc ψ c ∧ Continuous σ ∧ StrictMono σ ∧
    σ 0 = τ i.castSucc ∧ σ 1 = τ i.succ ∧
    ∀ u : unitInterval, c (u : ℝ) = (L (σ u) : ℂ) at hside
  choose c σ hreg hcont hmono hstart hend hpoint using hside
  have hdata (i : Fin (n + 1)) :
      IsRegularQuadraticArc ψ (c i) ∧ Continuous (σ i) ∧ StrictMono (σ i) ∧
      σ i 0 = τ i.castSucc ∧ σ i 1 = τ i.succ ∧
      ∀ u : unitInterval, c i (u : ℝ) = (L (σ i u) : ℂ) :=
    ⟨hreg i, hcont i, hmono i, hstart i, hend i, hpoint i⟩
  obtain ⟨hconnect, hsimple, htrace⟩ :=
    actual_regular_closed_chain_geometry L hLi n τ hτ0 hτ1 hτ c σ hdata
  have hH (j : Fin (n + 1)) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (c j u).im := by
    rw [hpoint j ⟨u, hu⟩]
    exact (L (σ j ⟨u, hu⟩)).im_pos
  have hc := regularQuadraticArc_closed_chain_isCornerLoop R q hq hp n c hreg hH hconnect hsimple
  have hJ : TauCeti.IsJordanCurve (⋃ j, c j '' Icc 0 1) := by
    have hh := actual_simple_subinterval_loop_isJordanCurve L 0 1 zero_lt_one
      (L.source.trans L.target.symm) hLi
    have hh' := hh.image UpperHalfPlane.continuous_coe.continuousOn UpperHalfPlane.coe_injective.injOn
    rw [htrace]
    have hI : Icc (0 : unitInterval) 1 = univ := by
      ext u
      simp only [mem_Icc, mem_univ, iff_true]
      exact ⟨bot_le, le_top⟩
    simpa only [Set.image_image, Function.comp_def, hI] using hh'
  have hCH : (⋃ j, c j '' Icc 0 1) ⊆ upperHalf := by
    rw [htrace]
    rintro z ⟨u, _, rfl⟩
    exact (L u).im_pos
  obtain ⟨a₀, r, hr, hmap, P, _, hP⟩ :=
    exists_affine_phiPolygon_of_upperHalf_cornerLoop hc hreg hJ hCH
  have hcorners := actual_closed_chain_follows_polygon_half_corners L n τ c σ hdata P a₀ r hP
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
  let F : Set (Fin (n + 1)) := {j | a₀ + (r : ℂ) * P.vert j = (L ⟨1 / 2, by norm_num⟩ : ℂ)}
  have hcount : 3 ≤ S.ncard := thm25_2_polygon hφ hφne P
  have hsub : S ⊆ ({0} : Set (Fin (n + 1))) ∪ F := by
    intro j hj
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    by_cases hjF : j ∈ F
    · exact Or.inr hjF
    exfalso
    obtain ⟨m, hm, hsmall⟩ := hj
    rcases hcorners j hj0 hjF with hc | hc
    · have hactual := followsActualPolygonCorner_of_trans_left A B P j hc
      have hlarge := quadraticGeodesicLocalAngleBound R q hq hp A ⟨hAgeo, Or.inr hAclock⟩
        a₀ r hr hmap (n + 1) P j 0 1 hactual m hm
      exact not_lt_of_ge hlarge hsmall
    · have hactual := followsActualPolygonCorner_of_trans_right A B P j hc
      have hlarge := quadraticGeodesicLocalAngleBound R q hq hp B ⟨hBgeo, Or.inr hBclock⟩
        a₀ r hr hmap (n + 1) P j 0 1 hactual m hm
      exact not_lt_of_ge hlarge hsmall
  have hvInj : Function.Injective P.vert := by
    intro i j hij
    have heq : P.side i 0 = P.side j 0 := (P.side_start i).trans (hij.trans (P.side_start j).symm)
    exact (P.simple i j 0 ⟨le_rfl, zero_lt_one⟩ 0 ⟨le_rfl, zero_lt_one⟩ heq).1
  have hFinj : Function.Injective (fun j => a₀ + (r : ℂ) * P.vert j) := by
    intro i j hij
    exact hvInj (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel hij))
  have hFsub : F.Subsingleton := by
    intro i hi j hj
    exact hFinj (hi.trans hj.symm)
  have hFcard : F.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hFsub
  have hupper : S.ncard ≤ 2 := by
    calc S.ncard ≤ (({0} : Set (Fin (n + 1))) ∪ F).ncard := Set.ncard_le_ncard hsub
      _ ≤ ({0} : Set (Fin (n + 1))).ncard + F.ncard := Set.ncard_union_le _ _
      _ ≤ 1 + 1 := add_le_add (by simp only [Set.ncard_singleton]; rfl) hFcard
      _ = 2 := rfl
  omega

end LowDimensionalTopology.Geometry.Teichmuller
