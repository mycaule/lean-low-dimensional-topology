/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDiscPeriodPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-! A loop in the full free class of an actual simple original geodesic
has a primitive hyperbolic full period on the unchanged original covering.
Actual lifted endpoints and the free covering action identify its supplied
period with an actual inner conjugate of the geodesic's full period.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

/-- The actual full periods of freely homotopic loops are conjugate in the
same covering group, with projective equality of the given matrices. -/
theorem realSL_periods_conjugate_of_freelyHomotopic
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hA : A ∈ Γ) (hB : B ∈ Γ)
    (α β : LiZhongQC.Loop X) (hα : LiZhongQC.Covers p A α) (hβ : LiZhongQC.Covers p B β)
    (hfree : LiZhongQC.FreelyHomotopic α β) :
    ∃ C : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      C ∈ Γ ∧ realSLMobius B = realSLMobius (C * A * C⁻¹) := by
  obtain ⟨c, hc, hproj, hend⟩ := hβ
  let d : C(I, ℍ) := ⟨fun t => c t, hc.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have hd (t : I) : p (d t) = β.2 t :=
    (hproj t t.property).trans (Path.extend_extends' β.2 t)
  obtain ⟨C, hC, hCend⟩ := LiZhongQC.s30a_fh_fwd hp hA hα hfree d hd
  have hBend : d 1 = B • d 0 := hend
  let F := (C * A * C⁻¹)⁻¹ * B
  have hF : F ∈ Γ := Γ.mul_mem
    (Γ.inv_mem (Γ.mul_mem (Γ.mul_mem hC hA) (Γ.inv_mem hC))) hB
  have hfix : F • d 0 = d 0 := by
    dsimp only [F]
    rw [mul_smul, ← hBend, hCend, inv_smul_smul]
  have htriv : realSLMobius F = 1 := by
    rcases LiZhongQC.s27g_actsFreely hp F hF (d 0) hfix with h | h
    · rw [h, map_one]
    · rw [h, realSLMobius_neg, map_one]
  refine ⟨C, hC, ?_⟩
  symm
  apply inv_mul_eq_one.mp
  simpa only [F, map_mul, map_inv] using htriv

/-- Any supplied actual full period of a loop in a simple original
geodesic's full free class is primitive and hyperbolic in the ORIGINAL
whole group. No compactness or representative-clock assumption is added. -/
theorem original_loop_period_primitive_of_freelyHomotopic_simple_geodesic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (α : LiZhongQC.Loop X) (hfree : LiZhongQC.FreelyHomotopic α q.toLoop)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ u : ℍ, M.halfPlaneCover (B • u) = M.halfPlaneCover u)
    (hcov : LiZhongQC.Covers M.halfPlaneCover B α) :
    IsPrimitive M.group (discCayleyMobius B) ∧ MobiusHyperbolic (discCayleyMobius B) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hAcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨C, hC, hreal⟩ := realSL_periods_conjugate_of_freelyHomotopic hp
    A B hAΓ ((hΓ B).mpr hdeck) q.toLoop α hAcov hcov (LiZhongQC.s30b_fh_symm hfree)
  let f := discCayleyMobius A
  let c := discCayleyMobius C
  have hc : c ∈ M.group := M.cayley_conjugate_mem_group_of_deck C
    (fun u => LiZhongQC.s30a_p_smul hp hC u)
  have hdisc : discCayleyMobius B = c * f * c⁻¹ := by
    change cayleyMobius * realSLMobius B * cayleyMobius⁻¹ = _
    rw [hreal, map_mul, map_mul, map_inv]
    dsimp only [c, f, discCayleyMobius]
    group
  have hgroup : Actions.subgroupConjugate c M.group = M.group := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact M.group.mul_mem (M.group.mul_mem hc hy) (M.group.inv_mem hc)
    · intro hx
      refine ⟨c⁻¹ * x * c, M.group.mul_mem (M.group.mul_mem (M.group.inv_mem hc) hx) hc, ?_⟩
      change c * (c⁻¹ * x * c) * c⁻¹ = x
      group
  have hprim := q.discPeriod_isPrimitive_of_covers M hq A
    (fun u => LiZhongQC.s30a_p_smul hp hAΓ u) hA ht hAcov
  have hf : MobiusHyperbolic f := mobiusHyperbolic_conjugation_forward
    (realSLMobius A) cayleyMobius ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  rw [hdisc]
  exact ⟨hgroup ▸ (isPrimitive_conjugation_iff M.group f c).mpr hprim,
    mobiusHyperbolic_conjugation_forward f c hf⟩

end LowDimensionalTopology.Geometry.Surfaces
