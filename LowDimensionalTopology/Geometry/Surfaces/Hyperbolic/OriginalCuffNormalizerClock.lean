/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffNativeFootPhase
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval MatrixGroups ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Align the actual original clock to the axis of its specified full-period matrix. -/
theorem OriginalClosedGeodesic.exists_equivariant_arclength_coordinate_of_covers
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    ∃ (γ : ℝ → ℍ) (κ : ℝ → ℝ),
      IsHGeodesicParam γ ∧ range γ = (hHyperbolicAxis A hA ht).carrier ∧
      Continuous κ ∧ StrictMono κ ∧
      (∀ t : ℝ, M.halfPlaneCover (γ (κ t)) = q.curve t) ∧
      (∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal) ∧
      ∀ t : ℝ, γ (t + q.length.toReal) = A • γ t := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨f, S, hproj, hS, hfS⟩ := q.locallyMinimizing.exists_hLine_lift
  let d : C(I, ℍ) := ⟨fun t => f (t : ℝ), f.continuous.comp continuous_subtype_val⟩
  have hd (t : I) : M.halfPlaneCover (d t) = q.toLoop.2 t := hproj t
  obtain ⟨C, hC, hend⟩ := LiZhongQC.s30a_fh_fwd hp hAΓ hcov
    (LiZhongQC.s30b_fh_of_eq (fun _ => rfl)) d hd
  change f 1 = (C * A * C⁻¹) • f 0 at hend
  let η : C(ℝ, ℍ) := ⟨fun t => C⁻¹ • f t, (continuous_const_smul C⁻¹).comp f.continuous⟩
  have hηproj (t : ℝ) : M.halfPlaneCover (η t) = q.curve t := by
    change M.halfPlaneCover (C⁻¹ • f t) = q.curve t
    rw [LiZhongQC.s30a_p_smul hp (Γ.inv_mem hC), hproj]
  have hηend : η 1 = A • η 0 := by
    change C⁻¹ • f 1 = A • (C⁻¹ • f 0)
    rw [hend]
    simp only [mul_smul, inv_smul_smul]
  have hperiod : ∀ t : ℝ, η (t + 1) = A • η t := by
    have hwhole : (fun t : ℝ => η (t + 1)) = (fun t => A • η t) := by
      apply hp.1.eq_of_comp_eq
        (η.continuous.comp (continuous_id.add continuous_const))
        ((continuous_const_smul A).comp η.continuous) ?_ 0 ?_
      · funext t
        change M.halfPlaneCover (η (t + 1)) = M.halfPlaneCover (A • η t)
        rw [hηproj, LiZhongQC.s30a_p_smul hp hAΓ, hηproj, q.periodic t]
      · change η (0 + 1) = A • η 0
        simpa only [zero_add] using hηend
    exact fun t => congrFun hwhole t
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hS
  obtain ⟨N, hN⟩ := LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine
    (show Isometry (fun z : ℍ => C⁻¹ • z) from isometry_smul ℍ C⁻¹) L
  have hηN : range η ⊆ N.carrier := by
    rintro _ ⟨t, rfl⟩
    rw [← hN]
    exact ⟨f t, hL.symm ▸ hfS (mem_range_self t), rfl⟩
  have hηinj := locallyInjective_actual_curve_lift q η hηproj
  have haxis := equivariant_arc_supporting_line_eq_axis A hA ht hηinj
    N.isHLine hηN 1 hperiod
  obtain ⟨γ, hγ, hγaxis, hT, hγperiod⟩ :=
    exists_unitSpeed_axis_with_actual_period A hA ht
  obtain ⟨κ, hκcont, hκorient, hκpoint⟩ := coordinate_on_isometric_line
    η.continuous hηinj hγ.1 (by rw [hγaxis, ← haxis]; exact hηN)
  have hκperiod (t : ℝ) :
      κ (t + 1) = κ t + hTranslationLength (hSLIsometry A) := by
    apply hγ.1.injective
    rw [hκpoint, hγperiod, hκpoint, hperiod]
  have hκmono : StrictMono κ := hκorient.resolve_right (by
    intro ha
    have he := ha (show (0 : ℝ) < 1 by norm_num)
    have hstep := hκperiod 0
    simp only [zero_add] at hstep
    linarith)
  have hlength : q.length.toReal = hTranslationLength (hSLIsometry A) := by
    rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hcov,
      ENNReal.toReal_ofReal hT.le]
  refine ⟨γ, κ, hγ, hγaxis, hκcont, hκmono, ?_, ?_, ?_⟩
  · intro t
    rw [hκpoint, hηproj]
  · intro t
    rw [hlength]
    exact hκperiod t
  · intro t
    rw [hlength]
    exact hγperiod t

/-- A positive translation in the specified real normalizer determines an
actual increasing full original arclength clock, with no clock certificate
from the caller. The native translation is the entire original BV period. -/
theorem OriginalClosedGeodesic.exists_normalizer_arclength_clock_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (n : GL (Fin 2) ℝ) (hn : 0 < n.val.det) (T : ℝ) (hT : 0 < T)
    (hact : ∀ t, normalizerGeodesic n (t + T) = A • normalizerGeodesic n t) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧ StrictMono κ ∧
      (∀ t, M.halfPlaneCover (normalizerGeodesic n (κ t)) = q.curve t) ∧
      (∀ t, κ (t + 1) = κ t + q.length.toReal) ∧ T = q.length.toReal := by
  obtain ⟨γ, κ, hγ, hγrange, hκc, hκm, hproj, hκperiod, hγact⟩ :=
    q.exists_equivariant_arclength_coordinate_of_covers hp A hAΓ hA ht hcov
  obtain ⟨N, hN⟩ := exists_halfPlaneLine_of_isHLine (normalizerGeodesic_isHLine n hn)
  have hNinv : (A • · : ℍ → ℍ) '' N.carrier = N.carrier := by
    rw [hN]
    apply subset_antisymm
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t + T, hact t⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨normalizerGeodesic n (t - T), mem_range_self _, ?_⟩
      change A • normalizerGeodesic n (t - T) = normalizerGeodesic n t
      rw [← hact]
      congr 1
      ring
  have hNaxis := hHyperbolicAxis_unique_invariant A hA ht N hNinv
  have hnormrange : range (normalizerGeodesic n) = (hHyperbolicAxis A hA ht).carrier :=
    hN.symm.trans (congrArg HalfPlaneLine.carrier hNaxis)
  let f : ℝ → ℝ := fun t => Real.log (n • γ t).im
  have hfpoint (t : ℝ) : normalizerGeodesic n (f t) = γ t := by
    have hm : γ t ∈ range (normalizerGeodesic n) := by
      rw [hnormrange, ← hγrange]
      exact mem_range_self t
    apply normalizerGeodesic_parameter n (γ t)
    change γ t ∈ {z : ℍ | (n • z).re = 0}
    rw [← range_normalizerGeodesic n]
    exact hm
  have hf : Isometry f := Isometry.of_dist_eq (fun s t => by
    rw [← (normalizerGeodesic_isometry n hn).dist_eq, hfpoint, hfpoint, hγ.1.dist_eq])
  have hfperiod (t : ℝ) : f (t + q.length.toReal) = f t + T := by
    apply (normalizerGeodesic_isometry n hn).injective
    rw [hfpoint, hact, hfpoint, hγact]
  have hfplus : ∀ t, f t = f 0 + t := by
    rcases real_isometry_affine_cases f hf with hp | hm
    · exact hp
    · have hs : f q.length.toReal = f 0 + T := by simpa only [zero_add] using hfperiod 0
      rw [hm] at hs
      linarith [q.length_toReal_pos]
  have hperiod : T = q.length.toReal := by
    have hs : f q.length.toReal = f 0 + T := by simpa only [zero_add] using hfperiod 0
    rw [hfplus] at hs
    linarith
  refine ⟨fun t => f (κ t), hf.continuous.comp hκc, ?_, ?_, ?_, hperiod⟩
  · intro s t hst
    change f (κ s) < f (κ t)
    rw [hfplus (κ s), hfplus (κ t)]
    linarith only [hκm hst]
  · intro t
    rw [hfpoint, hproj]
  · intro t
    change f (κ (t + 1)) = f (κ t) + q.length.toReal
    rw [hκperiod, hfplus (κ t + q.length.toReal), hfplus (κ t)]
    ring

/-- The original full BV phase in any genuine positive full-period normalizer
is the logarithmic ratio of its actual lifted foot heights. The increasing
original clock is produced from the given full Covers relation. -/
theorem OriginalClosedGeodesic.twistPhase_eq_log_height_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (n : GL (Fin 2) ℝ) (hn : 0 < n.val.det) (T : ℝ) (hT : 0 < T)
    (hact : ∀ t, normalizerGeodesic n (t + T) = A • normalizerGeodesic n t)
    (c₀ c₁ : range q.curve) (p₀ p₁ : ℍ)
    (hz₀ : (n • p₀).re = 0) (hz₁ : (n • p₁).re = 0)
    (hc₀ : M.halfPlaneCover p₀ = c₀.val) (hc₁ : M.halfPlaneCover p₁ = c₁.val) :
    originalCuffTwistPhase q hq c₀ c₁ =
      Circle.exp (2 * Real.pi / q.length.toReal *
        (Real.log (n • p₁).im - Real.log (n • p₀).im)) := by
  obtain ⟨κ, hκc, hκm, hproj, hperiod, _hT⟩ :=
    q.exists_normalizer_arclength_clock_of_covers hp A hAΓ hA ht hcov n hn T hT hact
  exact originalCuffTwistPhase_of_normalized_native_feet q hq n hn hκc hκm hproj hperiod
    c₀ c₁ p₀ p₁ hz₀ hz₁ hc₀ hc₁

end LowDimensionalTopology.Geometry.Surfaces
