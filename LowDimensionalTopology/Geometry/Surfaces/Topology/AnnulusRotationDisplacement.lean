/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAnnulusHomeomorph
public import LowDimensionalTopology.External.PaperLib.Topology.Circle.MapDegree

/-! A continuous circle coordinate on the closed annulus has a continuous
real displacement under the literal full twist. The displacement is zero
on the lower edge and its circle degree full turns on the upper edge.
The circle-degree APIs are credited in the vendored source notices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The lifted angular displacement of any continuous annular circle
coordinate under the same literal full twist, with its exact edge values. -/
theorem exists_annulus_rotation_displacement (f : C(Circle × I, Circle)) :
    ∃ D : C(Circle × I, ℝ),
      (∀ p, Circle.exp (D p) = f (dehnAnnulusHomeomorph p) / f p) ∧
      (∀ s, D (s, 0) = 0) ∧
      ∀ s, D (s, 1) = ((f.comp ⟨fun z : Circle => (z, (1 : I)), by fun_prop⟩).circleDegree : ℝ) *
        (2 * Real.pi) := by
  let H : C(I × (Circle × I), Circle) :=
    ⟨fun p => f (p.2.1 * Circle.exp (2 * Real.pi * (p.1 : ℝ) * (p.2.2 : ℝ)), p.2.2) / f p.2,
      by fun_prop⟩
  let Z : C(Circle × I, ℝ) := ContinuousMap.const _ 0
  have hH₀ (p : Circle × I) : H (0, p) = Circle.exp (Z p) := by simp [H, Z]
  let Θ := Circle.isCoveringMap_exp.liftHomotopy H Z hH₀
  have hΘ (t : I) (p : Circle × I) : Circle.exp (Θ (t, p)) = H (t, p) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H Z hH₀) (t, p)
  have hΘ₀ (p : Circle × I) : Θ (0, p) = 0 :=
    Circle.isCoveringMap_exp.liftHomotopy_zero H Z hH₀ p
  let D : C(Circle × I, ℝ) := Θ.comp ⟨fun p => (1, p), by fun_prop⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro p
    change Circle.exp (Θ (1, p)) =
      f (p.1 * Circle.exp (2 * Real.pi * (p.2 : ℝ)), p.2) / f p
    simpa only [H, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one] using hΘ 1 p
  · intro s
    have hc := Circle.isCoveringMap_exp.const_of_comp
      (g := fun t : I => Θ (t, (s, (0 : I)))) (by fun_prop)
      (fun a b => by simp only [hΘ, H, ContinuousMap.coe_mk, Set.Icc.coe_zero,
        mul_zero, Circle.exp_zero, mul_one]) 1 0
    exact hc.trans (hΘ₀ (s, 0))
  · intro s
    let f₁ : C(Circle, Circle) := f.comp ⟨fun z => (z, (1 : I)), by fun_prop⟩
    let γ : Path s s :=
      { toFun := fun t => s * Circle.expLoop t
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    let η : Path (1 : Circle) 1 :=
      { toFun := fun t => f₁ (γ t) / f₁ s
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hγ : Circle.degree γ = 1 := by
      rw [Circle.degree_congr γ ((Path.refl s).mul Circle.expLoop) (fun _ => rfl)]
      simp only [Circle.degree_mul, Circle.degree_refl, Circle.degree_expLoop, zero_add]
    have hη : Circle.degree η = f₁.circleDegree := by
      rw [Circle.degree_congr η ((γ.map f₁.continuous).mul (Path.refl (f₁ s)⁻¹))
        (fun _ => div_eq_mul_inv _ _)]
      rw [Circle.degree_mul, Circle.degree_refl, add_zero,
        f₁.degree_map_eq_circleDegree_mul, hγ, mul_one]
    have hlift (t : I) : Circle.exp (Θ (t, (s, (1 : I)))) = η t := by
      simpa only [H, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, η, γ, Path.coe_mk_mk,
        Circle.expLoop_apply, f₁, ContinuousMap.comp_apply] using hΘ t (s, 1)
    have hh := Circle.sub_eq_degree_mul η (θ := fun t => Θ (t, (s, (1 : I))))
      (by fun_prop) hlift
    rw [hΘ₀, sub_zero, hη] at hh
    exact hh

end LowDimensionalTopology.Geometry.Surfaces
