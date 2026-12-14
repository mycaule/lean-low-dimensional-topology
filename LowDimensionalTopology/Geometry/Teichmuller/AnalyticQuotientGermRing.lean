/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliNormalAnalyticDefinition

/-! Units and the identity principle for germs defined by an open analytic quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


open Metric
variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : M} {P : E → M} {z : E} {V : Set E}
    {A : Subring (M → ℂ)}

local notation "φ" => (Germ.coeRingHom (R := ℂ) (𝓝 m))
local notation "B" => A.map φ

private theorem analytic_mul_zero
    {f g : E → ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (h : ∀ᶠ x in 𝓝 z, f x * g x = 0) :
    (∀ᶠ x in 𝓝 z, f x = 0) ∨ ∀ᶠ x in 𝓝 z, g x = 0 := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨r, hr, hu⟩ := eventually_nhds_iff_ball.mp
    ((hf.eventually_analyticAt.and hg.eventually_analyticAt).and h)
  by_cases he : ∀ x ∈ ball z r, f x = 0
  · exact .inl (eventually_nhds_iff_ball.mpr ⟨r, hr, he⟩)
  push Not at he
  obtain ⟨x, hx, hn⟩ := he
  have hg' : AnalyticOnNhd ℂ g (ball z r) := fun y hy => (hu y hy).1.2
  have h0 : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx,
        (hu x hx).1.1.continuousAt.eventually_ne hn] with y hy hny
    exact (mul_eq_zero.mp (hu y hy).2).resolve_left hny
  exact .inr (Filter.Eventually.mono (eventually_mem_set.mpr (ball_mem_nhds z hr)) fun y hy =>
    hg'.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      isPreconnected_ball hx h0 hy)

theorem isDomain_of_pullback (hmap : Filter.map P (𝓝 z) = 𝓝 m)
    (ha : ∀ f ∈ A, AnalyticAt ℂ (f ∘ P) z) :
    IsDomain B := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨?_, inferInstance⟩
  constructor
  rintro ⟨a, ha'⟩ ⟨b, hb'⟩ h
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp ha'
  obtain ⟨g, hg, rfl⟩ := Subring.mem_map.mp hb'
  have hd : φ (f * g) = φ 0 := by
    rw [map_mul, map_zero]
    exact congrArg Subtype.val h
  have he : ∀ᶠ x in 𝓝 m, f x * g x = 0 := Germ.coe_eq.mp hd
  rw [← hmap, eventually_map] at he
  have pull (u : M → ℂ) (hu : ∀ᶠ x in 𝓝 z, (u ∘ P) x = 0) : φ u = 0 := by
    have hq : ∀ᶠ x in 𝓝 m, u x = 0 := by rw [← hmap, eventually_map]; exact hu
    exact (Germ.coe_eq.mpr (show u =ᶠ[𝓝 m] (0 : M → ℂ) from hq)).trans Germ.coe_zero
  exact (analytic_mul_zero (ha f hf) (ha g hg) he).imp
    (fun h => Subtype.ext (pull f h)) (fun h => Subtype.ext (pull g h))

/-- A nonzero value at the center makes the representative invertible as a germ. -/
theorem unit_of_value (hmap : Filter.map P (𝓝 z) = 𝓝 m) (hz : z ∈ V) (hm : P z = m)
    (ha : ∀ f, f ∈ A ↔ ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
      ∀ y ∈ V, P y ∈ U → AnalyticAt ℂ (f ∘ P) y)
    (a : B) (f : M → ℂ) (hf : f ∈ A) (he : φ f = a.val) (hn : f m ≠ 0) :
    IsUnit a := by
  obtain ⟨U, hU, hmU, hfU⟩ := (ha f).mp hf
  have hcont := (hfU z hz (hm ▸ hmU)).continuousAt
  have hnear : ∀ᶠ y in 𝓝 m, f y ≠ 0 := by
    rw [← hmap, eventually_map]
    exact hcont.eventually_ne (by simpa only [Function.comp_apply, hm] using hn)
  have hg : f⁻¹ ∈ A := by
    obtain ⟨W, hW, ho, hw⟩ := _root_.mem_nhds_iff.mp hnear
    refine (ha f⁻¹).mpr ⟨U ∩ W, hU.inter ho, ⟨hmU, hw⟩, fun y hy hY => ?_⟩
    exact (hfU y hy hY.1).inv (hW hY.2)
  refine IsUnit.of_mul_eq_one (⟨φ (f⁻¹), Subring.mem_map.mpr ⟨_, hg, rfl⟩⟩ : B)
    (Subtype.ext ?_)
  change a.val * φ f⁻¹ = 1
  rw [← he, ← map_mul]
  have hone : f * f⁻¹ =ᶠ[𝓝 m] (1 : M → ℂ) := by
    filter_upwards [hnear] with y hy using mul_inv_cancel₀ hy
  exact (Germ.coe_eq.mpr hone).trans Germ.coe_one

theorem isLocalRing_of_pullback (hmap : Filter.map P (𝓝 z) = 𝓝 m) (hz : z ∈ V) (hm : P z = m)
    (ha : ∀ f, f ∈ A ↔ ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
      ∀ y ∈ V, P y ∈ U → AnalyticAt ℂ (f ∘ P) y) :
    IsLocalRing B := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨f, hf, he⟩ := Subring.mem_map.mp a.property
  by_cases hn : f m = 0
  · right
    refine unit_of_value hmap hz hm ha (1-a) (1-f) (A.sub_mem A.one_mem hf) ?_ ?_
    · rw [map_sub, map_one, he]
      rfl
    · simp [hn]
  exact .inl (unit_of_value hmap hz hm ha a f hf he hn)

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
