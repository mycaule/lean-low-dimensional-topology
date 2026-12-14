/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteGeodesicComponents

/-! Local connected sides of an actual original geodesic cut can be
chosen inside any prescribed original open neighborhood. A true boundary
point of an actual complementary component is accumulated by at least one
of those connected sides belonging entirely to that same component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Restrict the actual axis chart to the original open neighborhood
before constructing its finite local complementary pieces. -/
theorem axis_chart_local_complement_subset
    {X : Type} [TopologicalSpace X] {K : Set X}
    (e : OpenPartialHomeomorph X ℂ) (x : X) (hx : x ∈ e.source)
    (haxis : ∀ y ∈ e.source, y ∈ K ↔ (e y).re = 0)
    (O : Set X) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧
      ∃ F : Finset (Set X), (∀ A ∈ F, IsPreconnected A) ∧ (⋃ A ∈ F, A) = W \ K := by
  classical
  let : Nonempty O := ⟨⟨x, hxO⟩⟩
  let j : OpenPartialHomeomorph O X :=
    hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let e' : OpenPartialHomeomorph O ℂ := j.trans e
  have hx' : (⟨x, hxO⟩ : O) ∈ e'.source := by
    change (⟨x, hxO⟩ : O) ∈ univ ∧ x ∈ e.source
    exact ⟨mem_univ _, hx⟩
  have haxis' (y : O) (hy : y ∈ e'.source) : y ∈ Subtype.val ⁻¹' K ↔ (e' y).re = 0 := by
    change y.val ∈ K ↔ (e y.val).re = 0
    exact haxis y.val hy.2
  obtain ⟨W', hW', hxW', F', hF', hcover⟩ :=
    axis_chart_local_complement e' ⟨x, hxO⟩ hx' haxis'
  let W := Subtype.val '' W'
  let F := F'.image (fun A : Set O => Subtype.val '' A)
  have hFU : (⋃ A ∈ F, A) = Subtype.val '' (⋃ A ∈ F', A) := by
    ext y
    constructor
    · intro hy
      obtain ⟨A, hAF, hyA⟩ := mem_iUnion₂.mp hy
      obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hAF
      obtain ⟨b, hb, rfl⟩ := hyA
      exact ⟨b, mem_iUnion₂.mpr ⟨B, hBF, hb⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨A, hAF, hbA⟩ := mem_iUnion₂.mp hb
      exact mem_iUnion₂.mpr ⟨Subtype.val '' A, Finset.mem_image.mpr ⟨A, hAF, rfl⟩, ⟨b, hbA, rfl⟩⟩
  refine ⟨W, hO.isOpenEmbedding_subtypeVal.isOpenMap W' hW',
    ⟨⟨x, hxO⟩, hxW', rfl⟩, ?_, F, ?_, ?_⟩
  · rintro _ ⟨y, _hy, rfl⟩
    exact y.property
  · intro A hAF
    obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hAF
    exact (hF' B hBF).image Subtype.val continuous_subtype_val.continuousOn
  · rw [hFU, hcover, image_sdiff_preimage]

/-- An actual component-closure point is accumulated by a whole connected
local side belonging to that same component, even when two sides project
to the same original cuff. -/
theorem exists_preconnected_local_side_of_component_closure
    {X : Type} [TopologicalSpace X] (K : Set X) (y x : X)
    (hx : x ∈ closure (connectedComponentIn Kᶜ y))
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W)
    (F : Finset (Set X)) (hF : ∀ A ∈ F, IsPreconnected A)
    (hcover : (⋃ A ∈ F, A) = W \ K) :
    ∃ A : Set X, IsPreconnected A ∧ A ⊆ connectedComponentIn Kᶜ y ∧ A ⊆ W ∧ x ∈ closure A := by
  classical
  let G := F.filter (fun A => A ⊆ connectedComponentIn Kᶜ y)
  have hAV (A : Set X) (hA : A ∈ F) : A ⊆ Kᶜ := by
    intro z hz
    exact ((hcover ▸ mem_iUnion₂.mpr ⟨A, hA, hz⟩) : z ∈ W \ K).2
  have hAW (A : Set X) (hA : A ∈ F) : A ⊆ W := by
    intro z hz
    exact ((hcover ▸ mem_iUnion₂.mpr ⟨A, hA, hz⟩) : z ∈ W \ K).1
  have hWP : W ∩ connectedComponentIn Kᶜ y = ⋃ A ∈ G, A := by
    ext z
    constructor
    · rintro ⟨hzW, hzP⟩
      have hzK : z ∉ K := connectedComponentIn_subset Kᶜ y hzP
      obtain ⟨A, hAF, hzA⟩ := mem_iUnion₂.mp (hcover.symm ▸ (show z ∈ W \ K from ⟨hzW, hzK⟩))
      have hAP : A ⊆ connectedComponentIn Kᶜ y := by
        rw [connectedComponentIn_eq hzP]
        exact (hF A hAF).subset_connectedComponentIn hzA (hAV A hAF)
      exact mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hAP⟩, hzA⟩
    · intro hz
      obtain ⟨A, hAG, hzA⟩ := mem_iUnion₂.mp hz
      have hAF := (Finset.mem_filter.mp hAG).1
      exact ⟨hAW A hAF hzA, (Finset.mem_filter.mp hAG).2 hzA⟩
  have hxU : x ∈ closure (⋃ A ∈ G, A) := hWP ▸ hW.inter_closure ⟨hxW, hx⟩
  rw [G.closure_biUnion] at hxU
  obtain ⟨A, hAG, hxA⟩ := mem_iUnion₂.mp hxU
  have hAF := (Finset.mem_filter.mp hAG).1
  exact ⟨A, hF A hAF, (Finset.mem_filter.mp hAG).2, hAW A hAF, hxA⟩

end LowDimensionalTopology.Geometry.Surfaces
