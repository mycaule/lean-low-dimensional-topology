/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMappedCuffPeriods
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffFreeHomotopyClock
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel

/-! The full period of a specified intrinsic peripheral cuff is conjugate,
in the SAME whole source deck group, to the full prescribed global cuff
period or its inverse. Proper powers are excluded by the literal full
original clocks and the actual cuff-map homeomorphism. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Mobius LiZhongQC

/-- Two genuine full covers of the SAME original loop have conjugate
projective deck elements in the same actual uniformization group. -/
theorem original_covers_same_loop_projective_conjugacy
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : IsUniformization Γ p) (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hAΓ : A ∈ Γ) (hBΓ : B ∈ Γ) (α : Loop X)
    (hcovA : Covers p A α) (hcovB : Covers p B α) :
    ∃ C : Matrix.SpecialLinearGroup (Fin 2) ℝ, C ∈ Γ ∧
      realSLMobius (C * A * C⁻¹) = realSLMobius B := by
  obtain ⟨γ, hγ, hproj, hend⟩ := hcovB
  let d : C(I, ℍ) := ⟨fun t => γ t, hγ.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have hd (t : I) : p (d t) = α.2 t := by
    rw [show p (d t) = p (γ t.val) from rfl, hproj t.val t.property, Path.extend_apply _ t.property]
  obtain ⟨C, hCΓ, hCend⟩ := s30a_fh_fwd hp hAΓ hcovA (s30b_fh_of_eq (fun _ => rfl)) d hd
  let E := C * A * C⁻¹
  have hEΓ : E ∈ Γ := Γ.mul_mem (Γ.mul_mem hCΓ hAΓ) (Γ.inv_mem hCΓ)
  have hfix : (E⁻¹ * B) • γ 0 = γ 0 := by
    rw [mul_smul, ← hend]
    have he : γ 1 = E • γ 0 := hCend
    rw [he, inv_smul_smul]
  have hzero : realSLMobius (E⁻¹ * B) = 1 := by
    rcases s27g_actsFreely hp (E⁻¹ * B) (Γ.mul_mem (Γ.inv_mem hEΓ) hBΓ) (γ 0) hfix with h | h
    · rw [h, map_one]
    · rw [h, realSLMobius_neg, map_one]
  refine ⟨C, hCΓ, ?_⟩
  have he : (realSLMobius E)⁻¹ * realSLMobius B = 1 := by
    simpa only [map_inv, map_mul] using hzero
  exact inv_mul_eq_one.mp he

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- The actual projection is injective on each prescribed intrinsic cuff. -/
theorem OriginalFNIntrinsicPants.projection_injOn_cuff
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3) :
    InjOn D.projection (range (D.cuff i).curve) := by
  intro x hx y hy hxy
  have hmap : D.cuffMap i ⟨x, hx⟩ = D.cuffMap i ⟨y, hy⟩ := by
    apply Subtype.ext
    rw [D.cuffMap_val, D.cuffMap_val]
    exact hxy
  exact congrArg Subtype.val ((D.cuffMap i).injective hmap)

/-- A specified canonical intrinsic full-period matrix covers the full
prescribed original global cuff, in one of its two genuine orientations. -/
theorem OriginalFNIntrinsicPants.global_cuff_covers_or_reverse_of_canonical_period
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M C D.seed))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → D.Extension))
    (htrace : range q.curve = range (D.cuff i).curve)
    (hglobal : Function.Injective ((global i).periodic.lift : AddCircle (1 : ℝ) → X))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ u, M.halfPlaneCover (A • u) = M.halfPlaneCover u)
    (hcov : Covers (pantsNielsenExtensionModel M C D.seed).halfPlaneCover A q.toLoop) :
    Covers M.halfPlaneCover A (global i).toLoop ∨
      Covers M.halfPlaneCover A ⟨(global i).toLoop.1, (global i).toLoop.2.symm⟩ := by
  let B := pantsNielsenExtensionModel M C D.seed
  have hproj (u : ℍ) : D.projection (B.halfPlaneCover u) = M.halfPlaneCover u :=
    D.projection_eq (originalSLDiscCoordinate u)
  obtain ⟨r, hr, _hprefix, _hlength⟩ := B.exists_image_original_closed_geodesic M D.projection
    (IsometryEquiv.refl ℍ) (fun u => (hproj u).symm) q
  have hcircle (t : AddCircle (1 : ℝ)) : r.periodic.lift t = D.projection (q.periodic.lift t) := by
    induction t using QuotientAddGroup.induction_on with
    | H t => exact hr t
  have hqmem (t : AddCircle (1 : ℝ)) : q.periodic.lift t ∈ range (D.cuff i).curve := by
    rw [← htrace]
    induction t using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, rfl⟩
  have hrsimple : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) := by
    intro s t hst
    apply hq
    apply D.projection_injOn_cuff i (hqmem s) (hqmem t)
    rwa [← hcircle, ← hcircle]
  have hrtrace : range r.curve = range (global i).curve := by
    rw [show r.curve = D.projection ∘ q.curve from funext hr, range_comp, htrace]
    exact D.projection_image_cuff i
  have hcr : Covers M.halfPlaneCover A r.toLoop := by
    obtain ⟨γ, hγ, hcover, hend⟩ := hcov
    refine ⟨γ, hγ, ?_, hend⟩
    intro t ht
    rw [← hproj, hcover t ht, Path.extend_apply _ ht, Path.extend_apply _ ht]
    exact (hr t).symm
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓ : A ∈ Γ := (hΓ A).mpr hdeck
  rcases (global i).free_or_reverse_of_simple_trace_eq r hglobal hrsimple hrtrace.symm with h | h
  · exact Or.inl (covers_of_oriented_free_homotopy hp A hAΓ hcr h)
  · exact Or.inr (covers_of_oriented_free_homotopy hp A hAΓ hcr h)

/-- The specified intrinsic full cuff period is conjugate, inside the
actual WHOLE source deck group, to the specified original global full
period or its inverse. The same matrices and their original clocks remain. -/
theorem OriginalFNIntrinsicPants.exists_canonical_period_global_conjugator
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M C D.seed))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → D.Extension))
    (htrace : range q.curve = range (D.cuff i).curve)
    (hglobal : Function.Injective ((global i).periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ M.halfPlaneCover)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ) (hBΓ : B ∈ Γ)
    (hcovA : Covers (pantsNielsenExtensionModel M C D.seed).halfPlaneCover A q.toLoop)
    (hcovB : Covers M.halfPlaneCover B (global i).toLoop) :
    ∃ K : Matrix.SpecialLinearGroup (Fin 2) ℝ, K ∈ Γ ∧
      (realSLMobius (K * A * K⁻¹) = realSLMobius B ∨
        realSLMobius (K * A * K⁻¹) = realSLMobius B⁻¹) := by
  let := R.toRiemannAtlas.toChartedSpace
  have hdeck := fun u => s30a_p_smul hp hAΓ u
  rcases D.global_cuff_covers_or_reverse_of_canonical_period i q hq htrace hglobal A hdeck hcovA with hc | hc
  · obtain ⟨K, hK, he⟩ := original_covers_same_loop_projective_conjugacy hp A B hAΓ hBΓ
      (global i).toLoop hc hcovB
    exact ⟨K, hK, Or.inl he⟩
  · obtain ⟨K, hK, he⟩ := original_covers_same_loop_projective_conjugacy hp A B⁻¹ hAΓ (Γ.inv_mem hBΓ)
      ⟨(global i).toLoop.1, (global i).toLoop.2.symm⟩ hc (covers_reverse hcovB)
    exact ⟨K, hK, Or.inr he⟩

end LowDimensionalTopology.Geometry.Teichmuller
