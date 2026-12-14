/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FrontierChordSeparation
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.AxisTwistDistanceLowerBound

/-! A simple chord cannot pass the next translate of its initial supporting line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian


local notation "O₁" => HalfPlaneLine.vertical 0

private theorem disjoint_logDilation_of_simple (L : HalfPlaneLine) (h : (O₁).HDisjoint L)
    {s : ℝ} (hs : 0 < s)
    (hd : Disjoint L.carrier ((hLogDilationSL s • · : ℍ → ℍ) '' L.carrier) ∨
      (hLogDilationSL s • · : ℍ → ℍ) '' L.carrier = L.carrier) :
    Disjoint L.carrier ((hLogDilationSL s • · : ℍ → ℍ) '' L.carrier) := by
  rcases hd with hd | he
  · exact hd
  obtain ⟨c,r,hr,rfl,_⟩ := vertical_hDisjoint_circle_data L h
  have hk : 1 < Real.exp (2 * s) := Real.one_lt_exp_iff.mpr (by positivity)
  simp_rw [logDilation_smul_eq_verticalDilation, verticalDilation_image_circle] at he
  have hrad := (HalfPlaneLine.circle.inj (HalfPlaneLine.carrier_injective he)).2
  exact ((lt_mul_of_one_lt_left hr hk).ne hrad.symm).elim

/-- The shadow of the terminal line lies strictly before the shadow
of the next translated initial line, as seen from the third cuff. -/
theorem frontier_projection_barrier {U : Set ℍ} (hu : IsOpen U) (hc : IsPreconnected U)
    (hO : (O₁).carrier ⊆ frontier U) (A B D L : HalfPlaneLine)
    (hA : A.carrier ⊆ frontier U) (hB : B.carrier ⊆ frontier U)
    (hD : D.carrier ⊆ frontier U)
    (hdA : Disjoint (O₁).carrier A.carrier) (hdB : Disjoint (O₁).carrier B.carrier)
    (hdD : Disjoint (O₁).carrier D.carrier)
    (hd : Disjoint A.carrier B.carrier) (hd' : Disjoint D.carrier B.carrier)
    {x y q : ℍ} (hx : x ∈ A.carrier) (hy : y ∈ B.carrier) (hq : q ∈ D.carrier)
    (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier)
    {s : ℝ} (hs : 0 < s) (hg : hLogDilationSL s • x ∈ D.carrier)
    (hdis : Disjoint L.carrier ((hLogDilationSL s • · : ℍ → ℍ) '' L.carrier) ∨
      (hLogDilationSL s • · : ℍ → ℍ) '' L.carrier = L.carrier) :
    verticalAxisProjectionCoordinate y < verticalAxisProjectionCoordinate q := by
  have hL := vertical_hDisjoint_of_boundary_chord hu hc hO A B L hA hB hdA hdB hd hx hy hxL hyL
  have hw := L.verticalAxisProjectionCoordinate_diameter_le_of_logDilation hL (2 * s)
    (by positivity) (by rw [show 2 * s / 2 = s by ring]; exact disjoint_logDilation_of_simple L hL hs hdis) y x hyL hxL
  rw [Real.dist_eq, abs_le] at hw
  have hcD : IsPreconnected D.carrier := by
    obtain ⟨γ,hγ,hcar⟩ := D.exists_isometric_param
    rw [← hcar]
    exact isPreconnected_range hγ.continuous
  by_contra! hle
  obtain ⟨z,hz,hzy⟩ := hcD.intermediate_value hq hg
    verticalAxisProjectionCoordinate_lipschitz.continuous.continuousOn
    (show verticalAxisProjectionCoordinate y ∈ Icc _ _ from
      ⟨hle, by rw [verticalAxisProjectionCoordinate_logDilation]; linarith [hw.2]⟩)
  exact frontier_projection_ne hu hc hO D B hD hB hdD hdB hd' hz hy hzy

end LowDimensionalTopology.Geometry.Hyperbolic
