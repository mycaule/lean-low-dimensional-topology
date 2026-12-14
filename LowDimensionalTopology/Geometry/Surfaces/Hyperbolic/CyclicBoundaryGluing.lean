/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicHyperbolicAnnulus
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

/-!
# Actual analytic gluing maps between equal-period hyperbolic cylinders

The lift `z ↦ -exp(t) / z` reverses the boundary clock, exchanges its two
sides, and descends through genuine cyclic covering fibers. The real lift
parameter is retained: adding an integral period changes the lift by exactly
that deck transformation, although it gives the same map on the cylinder.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic TauCeti TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

/-- The actual positive analytic hyperbolic isometry reversing a cuff clock
about the real arclength shift `t`. -/
def cyclicBoundaryLift (t : ℝ) : PSL(2, ℝ) :=
  (dilation t : SL(2, ℝ)) * pslS

theorem cyclicBoundaryLift_axis (t u : ℝ) :
    cyclicBoundaryLift t • geodesicLine 1 u = geodesicLine 1 (t - u) := by
  rw [smul_geodesicLine, mul_one]
  change geodesicLine (↑(dilation t) * pslS) u = _
  rw [geodesicLine_mul_pslS]
  simpa only [one_mul, sub_eq_add_neg] using geodesicLine_mul_dilation 1 t (-u)

/-- The lift conjugates every full real translation to its inverse. -/
theorem cyclicBoundaryLift_dilation (t u : ℝ) :
    cyclicBoundaryLift t * (dilation u : SL(2, ℝ)) =
      (dilation (-u) : SL(2, ℝ)) * cyclicBoundaryLift t := by
  have hs : pslS * (dilation u : SL(2, ℝ)) =
      (dilation (-u) : SL(2, ℝ)) * pslS := by
    simpa only [mul_assoc, pslS_mul_self, mul_one] using
      congrArg (fun x : PSL(2, ℝ) => x * pslS) (pslS_mul_dilation_mul_pslS u)
  dsimp only [cyclicBoundaryLift]
  rw [mul_assoc, hs, ← mul_assoc, ← QuotientGroup.mk_mul, ← dilation_add,
    add_comm t (-u), dilation_add, QuotientGroup.mk_mul, mul_assoc]

theorem cyclicBoundaryLift_involutive (t : ℝ) :
    Function.Involutive (fun z : ℍ => cyclicBoundaryLift t • z) := by
  intro z
  have hh : cyclicBoundaryLift t * cyclicBoundaryLift t = 1 := by
    dsimp only [cyclicBoundaryLift]
    rw [mul_assoc, ← mul_assoc pslS, pslS_mul_dilation_mul_pslS,
      ← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero, QuotientGroup.mk_one]
  change cyclicBoundaryLift t • (cyclicBoundaryLift t • z) = z
  rw [← mul_smul, hh, one_smul]

/-- Distinct real shifts really give distinct lifts, including integral
period changes. -/
theorem cyclicBoundaryLift_injective : Function.Injective cyclicBoundaryLift := by
  intro t u h
  have hh := congrArg (fun g : PSL(2, ℝ) => g • geodesicLine 1 0) h
  simp only [cyclicBoundaryLift_axis, sub_zero] at hh
  exact geodesicLine_injective 1 hh

/-- The integer branch is an actual deck translation on the lift. -/
theorem cyclicBoundaryLift_add_period (t L : ℝ) (n : ℤ) :
    cyclicBoundaryLift (t + n * L) =
      (dilation (n * L) : SL(2, ℝ)) * cyclicBoundaryLift t := by
  dsimp only [cyclicBoundaryLift]
  rw [add_comm t, dilation_add, QuotientGroup.mk_mul, mul_assoc]

/-- In the normalized covering coordinate, the map exchanges the two
open half-planes. This does not identify a pants kernel's inward side. -/
theorem cyclicBoundaryLift_positive_iff (t : ℝ) (z : ℍ) :
    0 < (cyclicBoundaryLift t • z : ℍ).re ↔ z.re < 0 := by
  have hnorm : 0 < Complex.normSq (z : ℂ) :=
    Complex.normSq_pos.mpr z.ne_zero
  have hre : (cyclicBoundaryLift t • z : ℍ).re =
      Real.exp t * (-z.re / Complex.normSq (z : ℂ)) := by
    rw [cyclicBoundaryLift, mul_smul, UpperHalfPlane.pslMk_smul]
    change (((dilation t • (pslS • z) : ℍ) : ℂ)).re = _
    rw [coe_dilation_smul, Complex.re_ofReal_mul, UpperHalfPlane.coe_re, re_pslS_smul]
  rw [hre, mul_pos_iff_of_pos_left (Real.exp_pos t), div_pos_iff_of_pos_right hnorm,
    neg_pos]

theorem cyclicBoundaryLift_negative_iff (t : ℝ) (z : ℍ) :
    (cyclicBoundaryLift t • z : ℍ).re < 0 ↔ 0 < z.re := by
  have hh := cyclicBoundaryLift_positive_iff t (cyclicBoundaryLift t • z)
  have hi : cyclicBoundaryLift t • (cyclicBoundaryLift t • z) = z :=
    cyclicBoundaryLift_involutive t z
  rw [hi] at hh
  exact hh.symm

/-- The original angular convention uses the entire cuff period `L`. -/
def cyclicBoundaryAngleLift (L angle : ℝ) : PSL(2, ℝ) :=
  cyclicBoundaryLift (L * angle / (2 * Real.pi))

/-- Every integral angular branch is retained as a full deck translation
of the actual lifted gluing map. -/
theorem cyclicBoundaryAngleLift_add_turns (L angle : ℝ) (n : ℤ) :
    cyclicBoundaryAngleLift L (angle + 2 * Real.pi * n) =
      (dilation (n * L) : SL(2, ℝ)) * cyclicBoundaryAngleLift L angle := by
  have he : L * (angle + 2 * Real.pi * n) / (2 * Real.pi) =
      L * angle / (2 * Real.pi) + n * L := by
    field_simp [Real.pi_ne_zero]
  unfold cyclicBoundaryAngleLift
  rw [he]
  exact cyclicBoundaryLift_add_period (L * angle / (2 * Real.pi)) L n

theorem cyclicBoundaryLift_analytic (t : ℝ) :
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
      (fun z : ℍ => cyclicBoundaryLift t • z) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (cyclicBoundaryLift t)
  rw [← hA]
  simpa only [UpperHalfPlane.pslMk_smul] using
    riemannAnalyticMap_of_contMDiff_ofManifold
      (LiZhongQC.k22u_mdifferentiable_contMDiff (LiZhongQC.s27t_mdifferentiable_smul A))

private theorem analytic_homeomorph_of_cover_fibers
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (K : PSL(2, ℝ))
    (hker : ∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w ↔
      N.halfPlaneCover (K • z) = N.halfPlaneCover (K • w)) :
    ∃ F : X ≃ₜ Y, RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas F ∧
      (∀ z : ℍ, F (M.halfPlaneCover z) = N.halfPlaneCover (K • z)) ∧
      ∀ x y : X, N.distance (F x) (F y) = M.distance x y := by
  let p := M.halfPlaneCover
  let q : ℍ → Y := fun z => N.halfPlaneCover (K • z)
  let hps := M.halfPlaneCover_surjective
  let F : X → Y := fun x => q (Function.surjInv hps x)
  have hF (z : ℍ) : F (p z) = q z :=
    (hker _ z).mp (Function.surjInv_eq hps (p z))
  have hcomp : F ∘ p = q := funext hF
  have hq : Continuous q := N.halfPlaneCover_analytic.continuous.comp (continuous_const_smul K)
  have hFc : Continuous F := by
    apply (M.halfPlaneCover_covering.isQuotientMap hps).continuous_iff.mpr
    rw [hcomp]
    exact hq
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective K
  have hKa : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
      (fun z : ℍ => K • z) := by
    rw [← hA]
    simpa only [UpperHalfPlane.pslMk_smul] using
      riemannAnalyticMap_of_contMDiff_ofManifold
        (LiZhongQC.k22u_mdifferentiable_contMDiff (LiZhongQC.s27t_mdifferentiable_smul A))
  have hFa : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas F := by
    apply RiemannAnalyticMap.of_comp_surjective_localHomeomorph M.halfPlaneCover_analytic
      M.halfPlaneCover_covering.isLocalHomeomorph hps hFc
    rw [hcomp]
    exact N.halfPlaneCover_analytic.comp hKa
  have hbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      obtain ⟨z, rfl⟩ := hps x
      obtain ⟨w, rfl⟩ := hps y
      apply (hker z w).mpr
      exact (hF z).symm.trans (hxy.trans (hF w))
    · intro y
      obtain ⟨w, hw⟩ := N.halfPlaneCover_surjective y
      refine ⟨p (K⁻¹ • w), ?_⟩
      rw [hF]
      change N.halfPlaneCover (K • K⁻¹ • w) = y
      rwa [smul_inv_smul]
  let E := hFa.toHomeomorph hbij
  refine ⟨E, hFa, hF, ?_⟩
  exact M.analyticHomeomorph_distance N E hFa

/-- Equal actual full periods give analytic isometries of the two whole
cylinders for every real shift. The normalizing coordinates only describe
the actual covering fibers; the conclusion constructs the quotient map.
Its square uses both original half-plane projections. -/
theorem exists_analytic_cyclic_boundary_gluing
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (B C : PSL(2, ℝ)) (L : ℝ)
    (hM : ∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w ↔
      ∃ n : ℤ, B • w = ((dilation (n * L) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z)
    (hN : ∀ z w : ℍ, N.halfPlaneCover z = N.halfPlaneCover w ↔
      ∃ n : ℤ, C • w = ((dilation (n * L) : SL(2, ℝ)) : PSL(2, ℝ)) • C • z)
    (t : ℝ) :
    ∃ F : X ≃ₜ Y, RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas F ∧
      (∀ z : ℍ, F (M.halfPlaneCover z) =
        N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z)) ∧
      (∀ x y : X, N.distance (F x) (F y) = M.distance x y) ∧
      ∀ u : ℝ, F (M.halfPlaneCover (B⁻¹ • geodesicLine 1 u)) =
        N.halfPlaneCover (C⁻¹ • geodesicLine 1 (t - u)) := by
  let K := C⁻¹ * cyclicBoundaryLift t * B
  have hker (z w : ℍ) : M.halfPlaneCover z = M.halfPlaneCover w ↔
      N.halfPlaneCover (K • z) = N.halfPlaneCover (K • w) := by
    rw [hM, hN]
    have hK (v : ℍ) : C • K • v = cyclicBoundaryLift t • B • v := by
      simp only [K, mul_smul, smul_inv_smul]
    simp only [hK]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      rw [hn, ← mul_smul (cyclicBoundaryLift t), cyclicBoundaryLift_dilation, mul_smul]
      simp only [Int.cast_neg, neg_mul]
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      have hh := congrArg (fun v : ℍ => cyclicBoundaryLift t • v) hn
      have hi (v : ℍ) : cyclicBoundaryLift t • (cyclicBoundaryLift t • v) = v :=
        cyclicBoundaryLift_involutive t v
      rw [hi,
        ← mul_smul (cyclicBoundaryLift t), cyclicBoundaryLift_dilation, mul_smul,
        hi] at hh
      simpa only [Int.cast_neg, neg_mul] using hh
  obtain ⟨F, hFa, hsquare, hdist⟩ := analytic_homeomorph_of_cover_fibers M N K hker
  refine ⟨F, hFa, hsquare, hdist, fun u => ?_⟩
  rw [hsquare]
  simp only [K, mul_smul, smul_inv_smul, cyclicBoundaryLift_axis]

/-- The maps on the actual cylinders forget an integral full-period
shift, exactly because the two lifts differ by that actual deck
transformation. The preceding injectivity theorem shows the lifts retain
the real branch. -/
theorem cyclic_boundary_gluing_eq_add_period
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (B C : PSL(2, ℝ)) (L t : ℝ) (n : ℤ)
    (hN : ∀ z w : ℍ, N.halfPlaneCover z = N.halfPlaneCover w ↔
      ∃ k : ℤ, C • w = ((dilation (k * L) : SL(2, ℝ)) : PSL(2, ℝ)) • C • z)
    (F G : X → Y)
    (hF : ∀ z : ℍ, F (M.halfPlaneCover z) =
      N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z))
    (hG : ∀ z : ℍ, G (M.halfPlaneCover z) =
      N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift (t + n * L) * B) • z)) : F = G := by
  funext x
  obtain ⟨z, rfl⟩ := M.halfPlaneCover_surjective x
  rw [hF, hG]
  apply (hN _ _).mpr
  refine ⟨n, ?_⟩
  simp only [cyclicBoundaryLift_add_period, mul_smul, smul_inv_smul]

end LowDimensionalTopology.Geometry.Surfaces
