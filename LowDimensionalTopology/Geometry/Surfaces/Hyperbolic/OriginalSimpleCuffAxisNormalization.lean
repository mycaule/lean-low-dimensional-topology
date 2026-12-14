/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceStrips
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence
/-!
# Normalize a genuine negative lift along an original simple cuff

A true same-cover deck transformation aligns one point. The actual isolated
complete-line germs of the unchanged simple geodesic then force equality of
whole axes. The general interface also applies to a trace inside a genuinely
isolated frontier, retaining the older pants API as a specialization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

theorem HyperbolicSurfaceModel.exists_negative_line_normalization
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (Q T : Set X) (hQT : Q ⊆ T)
    (hlocal : ∀ u : ℍ, M.halfPlaneCover u ∈ T →
      ∃ (H : HalfPlaneLine) (O : Set ℍ), IsOpen O ∧ u ∈ O ∧
        H.carrier ⊆ O ∧ O ∩ M.halfPlaneCover ⁻¹' T = H.carrier)
    (L : HalfPlaneLine) (haxis : Q = M.halfPlaneCover '' L.carrier)
    (F : X ≃ₜ X) (hFq : F '' Q = Q)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ z, M.halfPlaneCover (g • z) = F (M.halfPlaneCover z)) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ z, M.halfPlaneCover (B • z) = M.halfPlaneCover z) ∧
      (Matrix.SpecialLinearGroup.mapGL ℝ B * g).val.det < 0 ∧
      (∀ z, M.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ B * g) • z) =
        F (M.halfPlaneCover z)) ∧
      L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B * g) = L := by
  obtain ⟨γ, _hγiso, hγrange⟩ := L.exists_isometric_param
  let u₀ := γ 0
  have huL : u₀ ∈ L.carrier := hγrange ▸ mem_range_self 0
  have hpu : M.halfPlaneCover u₀ ∈ Q := haxis.symm ▸ ⟨u₀, huL, rfl⟩
  have hFpu : F (M.halfPlaneCover u₀) ∈ Q := hFq ▸ mem_image_of_mem F hpu
  rw [haxis] at hFpu
  obtain ⟨v, hvL, hpv⟩ := hFpu
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨B, hB, hBmove⟩ := (hp.2.2.2 (g • u₀) v).mp ((hcover u₀).trans hpv.symm)
  have hdeckB := (hΓ B).mp hB
  let k : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ B * g
  have hkcover (z : ℍ) : M.halfPlaneCover (k • z) = F (M.halfPlaneCover z) := by
    change M.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ B * g) • z) = _
    rw [mul_smul]
    change M.halfPlaneCover (B • (g • z)) = _
    rw [hdeckB, hcover]
  have hkneg : k.val.det < 0 := by
    change Matrix.det (B.val * g.val) < 0
    rw [Matrix.det_mul, B.det_coe, one_mul]
    exact hg
  let K := L.realGLMap k
  have hK : K.carrier = (k • ·) '' L.carrier := L.realGLMap_carrier k
  have hvK : v ∈ K.carrier := by
    rw [hK]
    refine ⟨u₀, huL, ?_⟩
    change (Matrix.SpecialLinearGroup.mapGL ℝ B * g) • u₀ = v
    rw [mul_smul]
    exact hBmove
  have hLf (w : ℍ) (hw : w ∈ L.carrier) : M.halfPlaneCover w ∈ T :=
    hQT (haxis.symm ▸ ⟨w, hw, rfl⟩)
  have hKf (w : ℍ) (hw : w ∈ K.carrier) : M.halfPlaneCover w ∈ T := by
    rw [hK] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [hkcover]
    have hpu' : M.halfPlaneCover u ∈ Q := haxis.symm ▸ ⟨u, hu, rfl⟩
    exact hQT (hFq ▸ mem_image_of_mem F hpu')
  obtain ⟨H, O, hO, hvO, _hHO, hfront⟩ :=
    hlocal v (hLf v hvL)
  have hLH : L = H := halfPlaneLine_eq_of_open_segment H L O hO ⟨v, hvL, hvO⟩ (by
    rintro w ⟨hwL, hwO⟩
    exact hfront ▸ (show w ∈ O ∩ M.halfPlaneCover ⁻¹' T from ⟨hwO, hLf w hwL⟩))
  have hKH : K = H := halfPlaneLine_eq_of_open_segment H K O hO ⟨v, hvK, hvO⟩ (by
    rintro w ⟨hwK, hwO⟩
    exact hfront ▸ (show w ∈ O ∩ M.halfPlaneCover ⁻¹' T from ⟨hwO, hKf w hwK⟩))
  exact ⟨B, hdeckB, hkneg, hkcover, hKH.trans hLH.symm⟩

theorem HyperbolicSurfaceModel.exists_negative_simple_cuff_axis_normalization
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (F : X ≃ₜ X) (hFq : F '' range q.curve = range q.curve)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ z, M.halfPlaneCover (g • z) = F (M.halfPlaneCover z)) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ z, M.halfPlaneCover (B • z) = M.halfPlaneCover z) ∧
      (Matrix.SpecialLinearGroup.mapGL ℝ B * g).val.det < 0 ∧
      (∀ z, M.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ B * g) • z) =
        F (M.halfPlaneCover z)) ∧
      L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B * g) = L :=
  M.exists_negative_line_normalization (range q.curve) (range q.curve) subset_rfl
    (fun u hu => q.trace_preimage_isolated_line hq u hu) L haxis F hFq g hg hcover

end LowDimensionalTopology.Geometry.Surfaces
