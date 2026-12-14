/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreFormGerms
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicOneFormLocalCoefficients

/-! An actual nowhere-zero differential on the compact cubic, with the prescribed normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


variable {l : LegendreParameter} (J : Reciprocal l)

theorem on_finite (a : LegendreAffineCurve l) :
    legendreFiniteZ l =ᶠ[𝓝 (a : Cmp l)] patch (1 : Map l) Z ∧
      legendreFiniteW l =ᶠ[𝓝 (a : Cmp l)] patch (1 : Map l) W := by
  have h (p : Cmp l) (hp : (1 : Map l) p ≠ OnePoint.infty) :
      legendreFiniteZ l p = patch (1 : Map l) Z p ∧ legendreFiniteW l p = patch (1 : Map l) W p := by
    obtain ⟨b, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show p ≠ OnePoint.infty from hp)
    simp only [patch, show (1 : Map l) ↑b = ↑b from rfl, inc_symm]
    exact ⟨rfl, rfl⟩
  have hu := (patch_open (1 : Map l)).eventually_mem (x := (a : Cmp l)) (OnePoint.coe_ne_infty a)
  exact ⟨hu.mono fun p hp => (h p hp).1, hu.mono fun p hp => (h p hp).2⟩

theorem finite_coordinates (a : LegendreAffineCurve l) :
    let := (atlas J).toChartedSpace
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (legendreFiniteZ l) (a : Cmp l) ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (legendreFiniteW l) (a : Cmp l) := by
  let := (atlas J).toChartedSpace
  obtain ⟨hx, hy⟩ := patch_mdiff J (Or.inl rfl) (p := (a : Cmp l)) (OnePoint.coe_ne_infty a)
  exact ⟨hx.congr_of_eventuallyEq (on_finite a).1, hy.congr_of_eventuallyEq (on_finite a).2⟩

theorem form_eq (a : LegendreAffineCurve l) (ha : a.val.2 ≠ 0) :
    let := (atlas J).toChartedSpace
    form J (a : Cmp l) = a.val.2⁻¹ • d (legendreFiniteZ l) (a : Cmp l) := by
  let := (atlas J).toChartedSpace
  have hw : patch (1 : Map l) W (a : Cmp l) = a.val.2 := (on_finite a).2.eq_of_nhds.symm
  dsimp only [form]
  rw [ite_eq_right (OnePoint.coe_ne_infty a), localForm_nonzero J (by rw [hw]; exact ha),
    d_germ (on_finite a).1, hw]

include J in
theorem realization_of_reciprocal : Nonempty (OriginalLegendreRealization l) := by
  let R := surface J
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  obtain ⟨A, hA⟩ := R.exists_holomorphicOneForm_of_local_coefficients (form J)
    (fun p => by
      obtain ⟨e, he, hx, g, hg, _, h⟩ := form_germ J p
      exact ⟨e, he, hx, g, hg, h⟩)
  have hg : R.HasGenus 1 := R.hasGenus_one_of_nonvanishing_form A (by
    intro p
    rw [hA]
    exact form_ne_zero J p)
  refine ⟨⟨R, hg, A, fun a => (finite_coordinates J a).1, fun a => (finite_coordinates J a).2,
    ?_⟩⟩
  intro a ha
  rw [hA]
  exact form_eq J a ha

end LowDimensionalTopology.Geometry.Surfaces.Legendre
