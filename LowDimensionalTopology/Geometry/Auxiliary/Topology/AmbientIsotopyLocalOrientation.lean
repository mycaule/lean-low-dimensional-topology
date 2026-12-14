/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the credited TauCeti ambient isotopy and local degree APIs. The proper
homotopy argument follows the projection construction used for translations
in TauCeti's LocalHomology/LocalIndex.lean; see its retained source notices.
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.HomeomorphLocalOrientation
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.Isotopy.Basic

/-! An actual ambient isotopy has proper evaluation because its total map
is a homeomorphism and the time interval is compact. Its final map therefore
preserves every actual homological orientation, even on a noncompact carrier.
No differentiability of the isotopy or its final map is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology
open TauCeti

/-- Evaluation of an ambient isotopy is proper on the whole time cylinder. -/
theorem ambientIsotopy_isProperMap {X : Type*} [TopologicalSpace X]
    (Φ : AmbientIsotopy X) : IsProperMap Φ.toContinuousMap := by
  have he : (Φ.toContinuousMap : _ → X) = Prod.snd ∘ Φ.totalHomeomorph := by
    funext p
    rw [Function.comp_apply, Φ.totalHomeomorph_apply]
  rw [he]
  exact isProperMap_snd_of_compactSpace.comp Φ.totalHomeomorph.isProperMap

/-- The endpoint of an actual ambient isotopy has degree one in the same
orientation, without requiring the manifold itself to be compact. -/
theorem ambientIsotopy_final_degree_one
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [ConnectedSpace X]
    {n : ℕ} (o : HomologicalOrientation X E n) (hE : Module.finrank ℝ E = n)
    (Φ : AmbientIsotopy X) : o.degree o hE Φ.final = 1 := by
  let H : (ContinuousMap.id X).Homotopy Φ.final := {
    toContinuousMap := Φ.toContinuousMap
    map_zero_left := Φ.map_zero_left
    map_one_left := fun x => (Φ.final_apply x).symm }
  have hdeg := o.degree_eq_of_homotopy o hE hE H (ambientIsotopy_isProperMap Φ)
  exact hdeg.symm.trans (o.degree_id hE)

/-- The actual local orientation is preserved pointwise by the final
homeomorphism of an ambient isotopy from the identity. -/
theorem homologicalOrientation_comap_eq_of_ambientIsotopy
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [ConnectedSpace X]
    {n : ℕ} (o : HomologicalOrientation X E n) (hE : Module.finrank ℝ E = n)
    (Φ : AmbientIsotopy X) : o.comap Φ.finalHomeomorph.isOpenEmbedding = o := by
  apply homologicalOrientation_comap_eq_of_degree_one o hE Φ.finalHomeomorph
  have he : ContinuousMap.ofClass Φ.finalHomeomorph = Φ.final := by
    ext x
    exact Φ.finalHomeomorph_apply x
  rw [he]
  exact ambientIsotopy_final_degree_one o hE Φ

end LowDimensionalTopology.Geometry.Auxiliary.Topology
