/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveWindingLocalOrientation

/-! Winding in a genuine target chart determines the local orientation
of an arbitrary parametrized topological surface sheet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open TauCeti Auxiliary.Analysis

set_option backward.isDefEq.respectTransparency false in
private theorem chart_local_generator_map
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (φ : OpenPartialHomeomorph X ℂ) (ψ : OpenPartialHomeomorph Y ℂ)
    (j : X → Y) (hj : IsOpenEmbedding j)
    (x : X) (hx : x ∈ φ.source) (hy : j x ∈ ψ.source) (he : ψ ∘ j = φ) :
    hj.localOrientationEquiv x 2
      (φ.localOrientationOfOrientedChart hx Complex.basisOneI.orientation Complex.finrank_real_complex) =
      ψ.localOrientationOfOrientedChart hy Complex.basisOneI.orientation Complex.finrank_real_complex := by
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  exact OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
    Complex.basisOneI.orientation Complex.finrank_real_complex ⟨j, hj.continuous⟩ φ ψ hx hy
    (Filter.EventuallyEq.of_eq he) (fun _ h => hj.injective h)

set_option backward.isDefEq.respectTransparency false in
/-- At a point of an actual surface sheet, positivity can be checked in
the distinguished chart of the original complex atlas. -/
theorem localOrientation_of_open_sheet_positive_chart
    {X V : Type} [TopologicalSpace X] [TopologicalSpace V] [T1Space V]
    (R : RiemannSurface X) (j : V → X) (hj : IsOpenEmbedding j)
    (u : V) (o : LocalOrientation V u 2)
    (h : let := R.toRiemannAtlas.toChartedSpace
      let χ := chartAt ℂ (j u)
      ∃ hq : IsOpenEmbedding (χ ∘ j),
        hq.localOrientationEquiv u 2 o = complexStandardLocalOrientation (χ (j u))) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    hj.localOrientationEquiv u 2 o = R.complexHomologicalOrientation (j u) := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := Nonempty.intro u
  let χ := chartAt ℂ (j u)
  obtain ⟨hq, ho⟩ := h
  let φ := IsOpenEmbedding.toOpenPartialHomeomorph (χ ∘ j) hq
  have hu : u ∈ φ.source := by simp [φ]
  have hv := chart_local_generator_map φ (OpenPartialHomeomorph.refl ℂ) (χ ∘ j) hq
    u hu (mem_univ _) rfl
  have hxo := (hq.localOrientationEquiv u 2).injective (ho.trans hv.symm)
  rw [hxo, R.complexHomologicalOrientation_apply]
  exact chart_local_generator_map φ χ j hj u hu (mem_chart_source ℂ _) rfl


end LowDimensionalTopology.Geometry.Surfaces
