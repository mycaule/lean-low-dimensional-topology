/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicBoundaryGluing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCollarFamily

/-!
# Gluing the actual full-period cylinders of original geodesics

The normalizing coordinates and both cylinders are constructed from the
actual original period elements. Equality of full original BV lengths is
the only comparison premise. No boundary atlas, gluing map, or prescribed
normalization is supplied as a certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

/-- Normalize the genuine cyclic covering fibers by the full original
period. The coordinate and its integer deck parameter are derived from the
actual hyperbolic period element. -/
theorem OriginalClosedGeodesic.cyclic_normalized_fibers_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup SL(2, ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : SL(2, ℝ)) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (f : M.group) (hf : f.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹) :
    ∃ B : PSL(2, ℝ), ∀ z w : ℍ,
      (M.cyclicQuotientModel f).halfPlaneCover z =
          (M.cyclicQuotientModel f).halfPlaneCover w ↔
        ∃ n : ℤ, B • w =
          ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z := by
  let N := M.cyclicQuotientModel f
  have hfh : MobiusHyperbolic f.val := by
    rw [hf]
    exact mobiusHyperbolic_conjugation_forward (realSLMobius A) cayleyMobius
      ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  obtain ⟨A₀, B, lam, hlam, e, hA₀, _he, hlength, hcoord⟩ :=
    N.annulusHomeomorph_of_hyperbolic_cyclic_group f.val hfh rfl
  have hAA : realSLMobius A₀ = realSLMobius A := by
    rw [hA₀, hf]
    group
  have hA₀hyp : MobiusHyperbolic (realSLMobius A₀) := by
    rw [hAA]
    exact (realSLMobius_hyperbolic_iff A hA).mpr ht
  have hA₀sq := (realSLMobius_hyperbolic_iff A₀ hA₀hyp.1.1).mp hA₀hyp
  have hA₀source : LiZhongQC.IsHyperbolic A₀ := by
    rw [Matrix.trace_fin_two] at hA₀sq
    change 2 < |A₀ 0 0 + A₀ 1 1|
    nlinarith [sq_abs (A₀ 0 0 + A₀ 1 1), abs_nonneg (A₀ 0 0 + A₀ 1 1)]
  have hL : Real.log (lam ^ 2) = q.length.toReal := by
    calc
      Real.log (lam ^ 2) = LiZhongQC.translationLength A₀ := hlength
      _ = hTranslationLength (hSLIsometry A₀) :=
        liZhong_translationLength_eq_native A₀ hA₀source
      _ = hTranslationLength (hSLIsometry A) :=
        congrArg hTranslationLength (Fuchsian.hSLIsometry_eq_of_realSLMobius_eq A₀ A hAA)
      _ = q.length.toReal := by
        rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hcov,
          ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos A hA ht).le]
  have hpower (n : ℤ) : ((lam : ℂ) ^ 2) ^ n =
      (Real.exp ((n : ℝ) * q.length.toReal) : ℂ) := by
    have he : (lam : ℂ) ^ 2 = Complex.exp (q.length.toReal : ℂ) := by
      rw [← Complex.ofReal_pow, ← hL, ← Complex.ofReal_exp,
        Real.exp_log (by positivity : 0 < lam ^ 2)]
    rw [he, ← Complex.exp_int_mul, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  refine ⟨(B : PSL(2, ℝ)), fun z w => ?_⟩
  have hcoordFiber : N.halfPlaneCover z = N.halfPlaneCover w ↔
      ∃ n : ℤ, ((B • w : ℍ) : ℂ) = ((lam : ℂ) ^ 2) ^ n * ((B • z : ℍ) : ℂ) := by
    rw [← e.injective.eq_iff, Subtype.ext_iff, hcoord, hcoord]
    exact dilationAnnulusCoordinate_fiber hlam (B • z) (B • w)
  rw [hcoordFiber]
  apply exists_congr
  intro n
  simp only [UpperHalfPlane.pslMk_smul]
  rw [UpperHalfPlane.ext_iff, coe_dilation_smul, hpower]

/-- Any two original full-period geodesics of the same length have actual
complete cyclic cylinders admitting every real-shift analytic boundary
gluing. The source periods, simple cyclic cores, original projections and
the exact reversed unit-speed axis clock are all retained. This constructs
the local gluing geometry; it does not claim that an entire closed surface
has already been assembled. -/
theorem OriginalClosedGeodesic.exists_full_period_cyclic_boundary_gluing
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hlen : q.length = r.length) :
    ∃ (f : M.group) (g : N.group) (B C : PSL(2, ℝ)),
      MobiusHyperbolic f.val ∧ MobiusHyperbolic g.val ∧
      q.HasDiscPeriod f.val ∧ r.HasDiscPeriod g.val ∧
      (∃ core : OriginalClosedGeodesic (M.cyclicQuotientModel f),
        core.HasDiscPeriod f.val ∧
        Function.Injective (core.periodic.lift : AddCircle (1 : ℝ) →
          MobiusDomainQuotient (M.cyclicQuotientDomain f)) ∧ core.length = q.length) ∧
      (∃ core : OriginalClosedGeodesic (N.cyclicQuotientModel g),
        core.HasDiscPeriod g.val ∧
        Function.Injective (core.periodic.lift : AddCircle (1 : ℝ) →
          MobiusDomainQuotient (N.cyclicQuotientDomain g)) ∧ core.length = r.length) ∧
      ∀ t : ℝ, ∃ F : MobiusDomainQuotient (M.cyclicQuotientDomain f) ≃ₜ
          MobiusDomainQuotient (N.cyclicQuotientDomain g),
        RiemannAnalyticMap (M.cyclicQuotientSurface f).toRiemannAtlas
          (N.cyclicQuotientSurface g).toRiemannAtlas F ∧
        (∀ z : ℍ, F ((M.cyclicQuotientModel f).halfPlaneCover z) =
          (N.cyclicQuotientModel g).halfPlaneCover
            ((C⁻¹ * cyclicBoundaryLift t * B) • z)) ∧
        (∀ x y, (N.cyclicQuotientModel g).distance (F x) (F y) =
          (M.cyclicQuotientModel f).distance x y) ∧
        ∀ u : ℝ, F ((M.cyclicQuotientModel f).halfPlaneCover
            (B⁻¹ • geodesicLine 1 u)) =
          (N.cyclicQuotientModel g).halfPlaneCover
            (C⁻¹ • geodesicLine 1 (t - u)) := by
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
  have hfh : MobiusHyperbolic f.val :=
    mobiusHyperbolic_conjugation_forward (realSLMobius A) cayleyMobius
      ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  have hgh : MobiusHyperbolic g.val :=
    mobiusHyperbolic_conjugation_forward (realSLMobius D) cayleyMobius
      ((realSLMobius_hyperbolic_iff D hD).mpr hDt)
  obtain ⟨B, hB⟩ := q.cyclic_normalized_fibers_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨C, hC⟩ := r.cyclic_normalized_fibers_of_covers hrp D hDΔ hD hDt hrcov g rfl
  obtain ⟨qc, _hqcov, hqperiod, hqinj, hqlen⟩ :=
    q.exists_cyclic_core_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨rc, _hrcov, hrperiod, hrinj, hrlen⟩ :=
    r.exists_cyclic_core_of_covers hrp D hDΔ hD hDt hrcov g rfl
  refine ⟨f, g, B, C, hfh, hgh, q.hasDiscPeriod_of_covers A hcov,
    r.hasDiscPeriod_of_covers D hrcov, ⟨qc, hqperiod, hqinj, hqlen⟩,
    ⟨rc, hrperiod, hrinj, hrlen⟩, fun t => ?_⟩
  apply exists_analytic_cyclic_boundary_gluing
    (M.cyclicQuotientModel f) (N.cyclicQuotientModel g) B C q.length.toReal hB
  intro z w
  simpa only [hlen] using hC z w

end LowDimensionalTopology.Geometry.Surfaces
