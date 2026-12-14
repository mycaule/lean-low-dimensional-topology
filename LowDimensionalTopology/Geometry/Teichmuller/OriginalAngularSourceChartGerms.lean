/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawInverseAtlas
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.DisplacementFunctions

/-! A literal source square with one of the actual raw angular point
maps selects a genuine inverse-sheet chart of that same atlas. Its local
coordinate is the same original positive real matrix action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic
local notation "Deck" => SL(2, ℝ)
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- Choose the actual inverse sheet at the given raw point, retaining
the literal source matrix and its entire germ. -/
theorem angularRawInverseChart_germ_of_source_square
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ℍ → X) (m : X ≃ₜ Y) (θ : Width) (s t : ℝ)
    (htop : ∀ b, IsOpen (angularChartDomain p s b) ∧
      IsLocalHomeomorph (angularRawChartMap p m θ t b))
    (f : ℍ → Y) (x : ℍ) (b : Fin 2) (B : Deck)
    (hBx : B • x ∈ angularChartDomain p s b)
    (hf : f =ᶠ[𝓝 x] fun z => angularRawChartMap p m θ t b (B • z)) :
    ∃ i : AngularRawInverseIndex p m θ s t,
      f x ∈ (angularRawInverseChart p m θ s t i).source ∧
      (fun z => angularRawInverseChart p m θ s t i (f z)) =ᶠ[𝓝 x] fun z : ℍ => B • z := by
  obtain ⟨l, hxl, hl⟩ := (htop b).2 (B • x)
  let L := l.restrOpen (angularChartDomain p s b) (htop b).1
  have hLq : angularRawChartMap p m θ t b = (L : ℍ → Y) := hl
  have hLU : L.source ⊆ angularChartDomain p s b := inter_subset_right
  let i : AngularRawInverseIndex p m θ s t := ⟨b, ⟨L, hLq, hLU⟩⟩
  have hxL : B • x ∈ L.source := ⟨hxl, hBx⟩
  have hvalue : L (B • x) = f x :=
    (congrFun hLq (B • x)).symm.trans hf.eq_of_nhds.symm
  refine ⟨i, ?_, ?_⟩
  · change f x ∈ L.target
    exact hvalue ▸ L.map_source hxL
  · have hnear := (hSLIsometry B).continuous.continuousAt.eventually (L.open_source.mem_nhds hxL)
    filter_upwards [hnear, hf] with z hz heq
    change L.symm (f z) = B • z
    rw [heq, congrFun hLq (B • z)]
    exact L.left_inv hz

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
