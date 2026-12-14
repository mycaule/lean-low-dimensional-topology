/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCutChamberSide

/-! The two literal copies of any given original FN realization determine
opposite actual whole chambers in every positive full cuff normalization.
The actual chosen stabilizer chambers are transported by the specified
Cayley coordinate and specified real SL normalizer. No preferred reference
realization, copy permutation or side hypothesis is introduced. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

set_option maxHeartbeats 800000 in
/-- At a specified lifted cuff point on its positively normalized axis,
the two genuine chambers of the literal prescribed copies lie on opposite
strict physical sides. This retains the arbitrary original realization. -/
theorem OriginalFNRealization.normalized_copyChambers_opposite_sides
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (u : extendedUnitDisc) (hu : M.discCover u ∈ range (D.cuff j).curve)
    (haxisu : (Q • originalSLDiscCoordinate.symm u).re = 0) :
    let E : extendedUnitDisc ≃ₜ ℍ :=
      originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
    let x : range (D.cuff j).curve := ⟨M.discCover u, hu⟩
    let C : Fin 2 → Set ℍ := fun c => E '' (D.copyChamber j x u rfl c).val
    (C 0 ⊆ {z : ℍ | z.re < 0} ∧ C 1 ⊆ {z : ℍ | 0 < z.re}) ∨
      (C 0 ⊆ {z : ℍ | 0 < z.re} ∧ C 1 ⊆ {z : ℍ | z.re < 0}) := by
  let E : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  let x : range (D.cuff j).curve := ⟨M.discCover u, hu⟩
  let C : Fin 2 → Set ℍ := fun c => E '' (D.copyChamber j x u rfl c).val
  let L := range (fun k => range (D.cuff k).curve)
  let K := E '' (M.discCover ⁻¹' ⋃₀ L)
  let F : ℍ ≃ₜ ℍ := Homeomorph.smul Q
  let w := originalSLDiscCoordinate.symm u
  have hFK : F '' (M.halfPlaneCover ⁻¹' ⋃₀ L) = K := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨originalSLDiscCoordinate v, hv, ?_⟩
      change Q • originalSLDiscCoordinate.symm (originalSLDiscCoordinate v) = Q • v
      rw [originalSLDiscCoordinate.symm_apply_apply]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨originalSLDiscCoordinate.symm v, ?_, rfl⟩
      change M.discCover (originalSLDiscCoordinate (originalSLDiscCoordinate.symm v)) ∈ ⋃₀ L
      rwa [originalSLDiscCoordinate.apply_symm_apply]
  have haxisK : (HalfPlaneLine.vertical 0).carrier ⊆ K := by
    intro z hz
    have htrace := (D.cuff j).trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA
    have hq : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈ range (D.cuff j).curve :=
      htrace.symm.le ⟨z, hz, rfl⟩
    rw [← hFK]
    refine ⟨Q⁻¹ • z, ⟨range (D.cuff j).curve, mem_range_self j, hq⟩, ?_⟩
    exact smul_inv_smul Q z
  have hwcut : M.halfPlaneCover w ∈ ⋃₀ L := by
    have he : M.halfPlaneCover w = M.discCover u := by
      change M.discCover (originalSLDiscCoordinate (originalSLDiscCoordinate.symm u)) = _
      rw [originalSLDiscCoordinate.apply_symm_apply]
    rw [he]
    exact ⟨range (D.cuff j).curve, mem_range_self j, hu⟩
  obtain ⟨l, O, hO, hwO, _hlO, hOK⟩ := M.halfPlane_geodesicCut_isolated_line L
    (finite_range _) D.decomposing.1.2 D.decomposing.1.1 w hwcut
  let H := l.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  have hH : F '' l.carrier = H.carrier := (l.realGLMap_carrier _).symm
  have hlocal : (F '' O) ∩ K = H.carrier := by
    rw [← hFK, ← image_inter F.injective, hOK, hH]
  have hline : HalfPlaneLine.vertical 0 = H :=
    halfPlaneLine_eq_of_open_segment H (.vertical 0) (F '' O) (F.isOpenMap _ hO)
      ⟨F w, haxisu, mem_image_of_mem F hwO⟩ (by
        rintro z ⟨hz, hzO⟩
        exact hlocal.le ⟨hzO, haxisK hz⟩)
  have hC (c : Fin 2) : C c ∈ nativeCutAdjacentComponents K (E u) :=
    cutAdjacentComponents_image_mem E (M.discCover ⁻¹' ⋃₀ L) u
      (D.copyChamber j x u rfl c).property
  have hne : C 0 ≠ C 1 := by
    intro he
    have hc : D.copyChamber j x u rfl 0 = D.copyChamber j x u rfl 1 :=
      Subtype.ext (E.injective.image_injective he)
    have hz : (0 : Fin 2) = 1 := D.copyChamber_injective j x u rfl hc
    exact (by decide : (0 : Fin 2) ≠ 1) hz
  apply native_adjacent_chambers_opposite_real_sides K haxisK (E u) (F '' O)
    (F.isOpenMap _ hO) (mem_image_of_mem F hwO) _ (C 0) (C 1) (hC 0) (hC 1) hne
  exact hlocal.trans (congrArg HalfPlaneLine.carrier hline).symm

end LowDimensionalTopology.Geometry.Teichmuller
