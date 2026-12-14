/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCyclicBoundaryGluing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDilationCover

/-! Actual cyclic gluing maps preserve the original geodesic cores and
their entire same-width intrinsic tubes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

theorem HyperbolicSurfaceModel.cyclicQuotientModel_halfPlaneCover_fibers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (A : SL(2, ℝ))
    (f : M.group) (hf : f.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹)
    (z w : ℍ) :
    (M.cyclicQuotientModel f).halfPlaneCover z =
        (M.cyclicQuotientModel f).halfPlaneCover w ↔
      ∃ n : ℤ, w = A ^ n • z := by
  rw [(M.cyclicQuotientModel f).halfPlaneCover_eq_iff_disc_group]
  have hact (n : ℤ) :
      (f.val ^ n).val (cayleyMobius.val (halfPlaneBoundaryPoint z)) =
        cayleyMobius.val (halfPlaneBoundaryPoint (A ^ n • z)) := by
    have hfn : f.val ^ n = cayleyMobius * realSLMobius (A ^ n) * cayleyMobius⁻¹ := by
      rw [hf, conj_zpow, map_zpow]
    rw [hfn]
    change (cayleyMobius * realSLMobius (A ^ n) * cayleyMobius⁻¹) •
        (cayleyMobius • halfPlaneBoundaryPoint z) = _
    simp only [mul_smul, inv_smul_smul]
    exact congrArg cayleyMobius.val (realSLMobius_action (A ^ n) z)
  constructor
  · rintro ⟨a, ha, haw⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ha
    rw [← hn, hact] at haw
    have hw := cayleyMobius.val.injective haw
    refine ⟨n, ?_⟩
    apply UpperHalfPlane.ext
    exact (OnePoint.coe_injective hw).symm
  · rintro ⟨n, rfl⟩
    exact ⟨f.val ^ n, (Subgroup.zpowers f.val).zpow_mem (Subgroup.mem_zpowers f.val) n, hact n⟩

private theorem zpow_smul_eq_of_smul_eq (A B : SL(2, ℝ))
    (h : ∀ z : ℍ, A • z = B • z) (n : ℤ) (z : ℍ) : A ^ n • z = B ^ n • z := by
  let φ := MulAction.toPermHom SL(2, ℝ) ℍ
  have he : φ A = φ B := Equiv.ext h
  have hn : φ (A ^ n) = φ (B ^ n) := by rw [map_zpow, map_zpow, he]
  exact congrArg (fun a : Equiv.Perm ℍ => a z) hn

/-- One genuine normalizing coordinate simultaneously identifies the
actual physical axis and all full-period cyclic covering fibers. -/
theorem OriginalClosedGeodesic.cyclic_normalized_axis_fibers_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup SL(2, ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : SL(2, ℝ)) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (f : M.group) (hf : f.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹) :
    ∃ B : PSL(2, ℝ),
      (hHyperbolicAxis A hA ht).carrier = {z : ℍ | (B • z).re = 0} ∧
      ∀ z w : ℍ, (M.cyclicQuotientModel f).halfPlaneCover z =
          (M.cyclicQuotientModel f).halfPlaneCover w ↔
        ∃ n : ℤ, B • w =
          ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z := by
  have hAsource : LiZhongQC.IsHyperbolic A := by
    have hh := ht
    rw [Matrix.trace_fin_two] at hh
    change 2 < |A 0 0 + A 1 1|
    nlinarith [sq_abs (A 0 0 + A 1 1), abs_nonneg (A 0 0 + A 1 1)]
  obtain ⟨B, lam, hlam, hlog, hBA⟩ := LiZhongQC.s30w_conj_dilation hAsource
  have hlength : hTranslationLength (hSLIsometry A) = q.length.toReal := by
    rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hcov,
      ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos A hA ht).le]
  have hL : Real.log (lam ^ 2) = q.length.toReal :=
    hlog.trans ((liZhong_translationLength_eq_native A hAsource).trans hlength)
  have hexp : Real.exp q.length.toReal = lam ^ 2 := by
    rw [← hL, Real.exp_log (by positivity : 0 < lam ^ 2)]
  have hact (z : ℍ) : (B * A * B⁻¹) • z = dilation q.length.toReal • z := by
    apply UpperHalfPlane.ext
    rw [hBA, coe_dilation_smul, hexp]
  have hactNative (z : ℍ) : (B * A * B⁻¹) • z =
      verticalDilationSL (Real.exp q.length.toReal) (Real.exp_pos _) • z := by
    apply UpperHalfPlane.ext
    rw [hBA, verticalDilationSL_coe, hexp]
  have haxis : (hHyperbolicAxis A hA ht).carrier = {z : ℍ | (B • z).re = 0} := by
    ext z
    rw [← hHyperbolic_translation_minimum A hA ht z, hlength]
    have hd : dist z (A • z) = dist (B • z)
        (verticalDilationSL (Real.exp q.length.toReal) (Real.exp_pos _) • (B • z)) := by
      rw [← hactNative]
      simp only [mul_smul, inv_smul_smul]
      exact ((isometry_smul ℍ B).dist_eq z (A • z)).symm
    rw [hd]
    have hne : Real.exp q.length.toReal ≠ 1 := by
      rw [Ne, Real.exp_eq_one_iff]
      exact q.length_toReal_pos.ne'
    have he : |Real.log (Real.exp q.length.toReal)| = q.length.toReal := by
      rw [Real.log_exp, abs_of_pos q.length_toReal_pos]
    simpa only [he, Set.mem_ofPred_eq] using
      dilation_translation_minimum_iff _ (Real.exp_pos _) hne (B • z)
  refine ⟨(B : PSL(2, ℝ)), ?_, ?_⟩
  · simpa only [UpperHalfPlane.pslMk_smul] using haxis
  · intro z w
    rw [M.cyclicQuotientModel_halfPlaneCover_fibers A f hf]
    apply exists_congr
    intro n
    have hn (v : ℍ) : B • (A ^ n • v) = dilation (n * q.length.toReal) • (B • v) := by
      have hh := zpow_smul_eq_of_smul_eq (B * A * B⁻¹) (dilation q.length.toReal) hact n (B • v)
      rw [conj_zpow, dilation_zpow, mul_smul, mul_smul, inv_smul_smul] at hh
      exact hh
    simp only [UpperHalfPlane.pslMk_smul]
    rw [← hn z, (MulAction.injective B).eq_iff]

/-- The normalized unit-speed axis gives the trace of the actual original
geodesic, including its entire original covering projection. -/
theorem OriginalClosedGeodesic.trace_eq_normalized_axis_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup SL(2, ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : SL(2, ℝ)) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (B : PSL(2, ℝ))
    (hB : (hHyperbolicAxis A hA ht).carrier = {z : ℍ | (B • z).re = 0}) :
    range q.curve = range (fun u : ℝ => M.halfPlaneCover (B⁻¹ • geodesicLine 1 u)) := by
  have haxis : (hHyperbolicAxis A hA ht).carrier = range (geodesicLine B⁻¹) := by
    ext z
    rw [hB, mem_range_geodesicLine_iff]
    simp only [mem_ofPred_eq, inv_inv]
  rw [q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov, haxis, ← range_comp]
  congr 1
  funext u
  rw [smul_geodesicLine, mul_one]
  rfl

/-- An actual analytic hyperbolic comparison carrying one whole original
trace onto the other preserves their full rectifiable intrinsic distances.
The statement uses neither AC clocks nor an auxiliary point-distance tube. -/
theorem OriginalClosedGeodesic.distanceToTrace_analytic_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (F : X ≃ₜ Y) (hF : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas F)
    (htrace : F '' range q.curve = range r.curve) (x : X) :
    r.distanceToTrace (F x) = q.distanceToTrace x := by
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N F hF
  obtain ⟨z, rfl⟩ := M.halfPlaneCover_surjective x
  rw [← hA, r.distanceToTrace_eq_lift_iInf, q.distanceToTrace_eq_lift_iInf]
  have hpre (w : ℍ) : M.halfPlaneCover w ∈ range q.curve ↔
      N.halfPlaneCover (A • w) ∈ range r.curve := by
    rw [hA, ← htrace]
    exact F.injective.mem_set_image.symm
  apply le_antisymm
  · apply le_iInf
    intro w
    let v : {v : ℍ // N.halfPlaneCover v ∈ range r.curve} :=
      ⟨A • w.val, (hpre w.val).mp w.property⟩
    exact (iInf_le _ v).trans_eq (by
      change ENNReal.ofReal (dist (A • z) (A • w.val)) = _
      rw [(isometry_smul ℍ A).dist_eq])
  · apply le_iInf
    intro w
    have hv : M.halfPlaneCover (A⁻¹ • w.val) ∈ range q.curve := by
      apply (hpre _).mpr
      simpa only [smul_inv_smul] using w.property
    let v : {v : ℍ // M.halfPlaneCover v ∈ range q.curve} := ⟨A⁻¹ • w.val, hv⟩
    exact (iInf_le _ v).trans_eq (by
      change ENNReal.ofReal (dist z (A⁻¹ • w.val)) = _
      rw [← (isometry_smul ℍ A).dist_eq z (A⁻¹ • w.val), smul_inv_smul])

/-- All actual intrinsic radial widths are preserved by the same analytic
whole-cylinder map. -/
theorem OriginalClosedGeodesic.tubularNeighborhood_analytic_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (F : X ≃ₜ Y) (hF : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas F)
    (htrace : F '' range q.curve = range r.curve) (a : ℝ) :
    F '' q.tubularNeighborhood a = r.tubularNeighborhood a := by
  ext y
  obtain ⟨x, rfl⟩ := F.surjective y
  rw [F.injective.mem_set_image]
  change (q.distanceToTrace x < ENNReal.ofReal a) ↔
    r.distanceToTrace (F x) < ENNReal.ofReal a
  rw [q.distanceToTrace_analytic_homeomorph r F hF htrace]

/-- The actual two full-period cyclic cores admit every real-shift
analytic isometry, with all their intrinsic tubes preserved. Both cores
are constructed in the original period quotients and have exactly the
given full BV lengths. -/
theorem OriginalClosedGeodesic.exists_full_period_cyclic_collar_gluing
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hlen : q.length = r.length) :
    ∃ (f : M.group) (g : N.group) (B C : PSL(2, ℝ))
      (qc : OriginalClosedGeodesic (M.cyclicQuotientModel f))
      (rc : OriginalClosedGeodesic (N.cyclicQuotientModel g)),
      q.HasDiscPeriod f.val ∧ r.HasDiscPeriod g.val ∧
      qc.HasDiscPeriod f.val ∧ rc.HasDiscPeriod g.val ∧
      Function.Injective (qc.periodic.lift : AddCircle (1 : ℝ) →
        MobiusDomainQuotient (M.cyclicQuotientDomain f)) ∧
      Function.Injective (rc.periodic.lift : AddCircle (1 : ℝ) →
        MobiusDomainQuotient (N.cyclicQuotientDomain g)) ∧
      qc.length = q.length ∧ rc.length = r.length ∧
      ∀ t : ℝ, ∃ F : MobiusDomainQuotient (M.cyclicQuotientDomain f) ≃ₜ
          MobiusDomainQuotient (N.cyclicQuotientDomain g),
        RiemannAnalyticMap (M.cyclicQuotientSurface f).toRiemannAtlas
          (N.cyclicQuotientSurface g).toRiemannAtlas F ∧
        (∀ z : ℍ, F ((M.cyclicQuotientModel f).halfPlaneCover z) =
          (N.cyclicQuotientModel g).halfPlaneCover
            ((C⁻¹ * cyclicBoundaryLift t * B) • z)) ∧
        (∀ x y, (N.cyclicQuotientModel g).distance (F x) (F y) =
          (M.cyclicQuotientModel f).distance x y) ∧
        (∀ u : ℝ, F ((M.cyclicQuotientModel f).halfPlaneCover
            (B⁻¹ • geodesicLine 1 u)) =
          (N.cyclicQuotientModel g).halfPlaneCover
            (C⁻¹ • geodesicLine 1 (t - u))) ∧
        F '' range qc.curve = range rc.curve ∧
        ∀ a : ℝ, F '' qc.tubularNeighborhood a = rc.tubularNeighborhood a := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hrp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨D, hDΔ, hrcov, hD, hDt⟩ := r.exists_actual_hyperbolic_cover hrp
  let f : M.group := ⟨cayleyMobius * realSLMobius A * cayleyMobius⁻¹,
    M.cayley_conjugate_mem_group_of_deck A
      (fun z => LiZhongQC.s30a_p_smul hp hAΓ z)⟩
  let g : N.group := ⟨cayleyMobius * realSLMobius D * cayleyMobius⁻¹,
    N.cayley_conjugate_mem_group_of_deck D
      (fun z => LiZhongQC.s30a_p_smul hrp hDΔ z)⟩
  obtain ⟨B, hBaxis, hB⟩ :=
    q.cyclic_normalized_axis_fibers_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨C, hCaxis, hC⟩ :=
    r.cyclic_normalized_axis_fibers_of_covers hrp D hDΔ hD hDt hrcov g rfl
  obtain ⟨qc, hqcov, hqperiod, hqinj, hqlen⟩ :=
    q.exists_cyclic_core_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨rc, hrcov', hrperiod, hrinj, hrlen⟩ :=
    r.exists_cyclic_core_of_covers hrp D hDΔ hD hDt hrcov g rfl
  let MQ := M.cyclicQuotientModel f
  let NR := N.cyclicQuotientModel g
  obtain ⟨ΓQ, hΓQ, hpQ⟩ := MQ.exists_halfPlaneCover_uniformization
  obtain ⟨ΔR, hΔR, hpR⟩ := NR.exists_halfPlaneCover_uniformization
  have hAQ : A ∈ ΓQ := (hΓQ A).mpr (M.cyclicQuotientModel_halfPlaneCover_deck A f rfl)
  have hDR : D ∈ ΔR := (hΔR D).mpr (N.cyclicQuotientModel_halfPlaneCover_deck D g rfl)
  have hqtrace := qc.trace_eq_normalized_axis_of_covers hpQ A hAQ hA ht hqcov B hBaxis
  have hrtrace := rc.trace_eq_normalized_axis_of_covers hpR D hDR hD hDt hrcov' C hCaxis
  refine ⟨f, g, B, C, qc, rc, q.hasDiscPeriod_of_covers A hcov,
    r.hasDiscPeriod_of_covers D hrcov, hqperiod, hrperiod, hqinj, hrinj, hqlen, hrlen,
    fun t => ?_⟩
  have hC' (z w : ℍ) : NR.halfPlaneCover z = NR.halfPlaneCover w ↔
      ∃ n : ℤ, C • w = ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • C • z := by
    simpa only [hlen] using hC z w
  obtain ⟨F, hFa, hsquare, hdist, hclock⟩ :=
    exists_analytic_cyclic_boundary_gluing MQ NR B C q.length.toReal hB hC' t
  have htrace : F '' range qc.curve = range rc.curve := by
    rw [hqtrace, hrtrace]
    apply subset_antisymm
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hclock]
      exact mem_range_self _
    · rintro _ ⟨u, rfl⟩
      refine ⟨MQ.halfPlaneCover (B⁻¹ • geodesicLine 1 (t - u)), mem_range_self _, ?_⟩
      rw [hclock, sub_sub_cancel]
  exact ⟨F, hFa, hsquare, hdist, hclock, htrace,
    fun a => qc.tubularNeighborhood_analytic_homeomorph rc F hFa htrace a⟩

end LowDimensionalTopology.Geometry.Surfaces
