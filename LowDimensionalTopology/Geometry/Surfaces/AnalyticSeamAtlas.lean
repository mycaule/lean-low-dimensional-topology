/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas

/-! Analytic gluing across disjoint seam charts, with no regularity imposed beyond actual complex changes of coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces


variable {I J X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Analytic sheets with disjoint images, together with a separate family
of mutually disjoint charts crossing their boundaries. -/
structure AnalyticSeamAtlas (I J X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  atlas : I → RiemannAtlas X
  sheet : I → OpenPartialHomeomorph X Y
  patch : J → OpenPartialHomeomorph ℂ Y
  sheets_disjoint : Pairwise (fun i j => Disjoint (sheet i).target (sheet j).target)
  patches_disjoint : Pairwise (fun i j => Disjoint (patch i).target (patch j).target)
  cover : ∀ y, (∃ i, y ∈ (sheet i).target) ∨ ∃ j, y ∈ (patch j).target
  analytic : ∀ j i, ∀ c ∈ (atlas i).charts,
    AnalyticOnNhd ℂ ((patch j).trans ((sheet i).symm.trans c))
      ((patch j).trans ((sheet i).symm.trans c)).source

namespace AnalyticSeamAtlas
variable (A : AnalyticSeamAtlas I J X Y)

private theorem same_sheet (i : I) (c : OpenPartialHomeomorph X ℂ)
    (hc : c ∈ (A.atlas i).charts) (d : OpenPartialHomeomorph X ℂ)
    (hd : d ∈ (A.atlas i).charts) :
    let p := (A.sheet i).symm.trans c
    let q := (A.sheet i).symm.trans d
    AnalyticOnNhd ℂ (p.symm.trans q) (p.symm.trans q).source := by
  intro p q z hz
  have hs : c.symm z ∈ (A.sheet i).source := hz.1.2
  have ht : (A.sheet i).symm (A.sheet i (c.symm z)) ∈ d.source := hz.2.2
  rw [(A.sheet i).left_inv hs] at ht
  apply ((A.atlas i).compatible _ hc _ hd z ⟨hz.1.1, ht⟩).congr
  filter_upwards [(p.symm.trans q).open_source.mem_nhds hz] with w hw
  change d (c.symm w) = d ((A.sheet i).symm (A.sheet i (c.symm w)))
  rw [(A.sheet i).left_inv hw.1.2]

/-- Take just the inherited sheet charts and the given crossing charts. -/
def glued : RiemannAtlas Y where
  charts := {e | (∃ i, ∃ c ∈ (A.atlas i).charts, e = (A.sheet i).symm.trans c) ∨
    ∃ j, e = (A.patch j).symm}
  cover := by
    intro y
    rcases A.cover y with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨c, hc, h⟩ := (A.atlas i).cover ((A.sheet i).symm y)
      exact ⟨_, Or.inl ⟨i, c, hc, rfl⟩, hi, h⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, hj⟩
  compatible := by
    rintro _ (⟨i, c, hc, rfl⟩ | ⟨j, rfl⟩) _ (⟨k, d, hd, rfl⟩ | ⟨l, rfl⟩)
    · by_cases h : i = k
      · subst k
        exact A.same_sheet i c hc d hd
      · intro z hz
        exact False.elim (disjoint_left.mp (A.sheets_disjoint h)
          ((A.sheet i).map_source hz.1.2) hz.2.1)
    · exact openPartialHomeomorph_analytic_inverse _ (A.analytic l i c hc)
    · exact A.analytic j k d hd
    · by_cases h : j = l
      · subst l
        exact openPartialHomeomorph_self_transition_analytic _
      · intro z hz
        exact False.elim (disjoint_left.mp (A.patches_disjoint h)
          ((A.patch j).map_source hz.1) hz.2)

theorem patch_mem (j : J) : (A.patch j).symm ∈ A.glued.charts := Or.inr ⟨j, rfl⟩

/-- Analytic maps into a sheet remain analytic in the new atlas. -/
theorem analytic_comp_sheet {Z : Type} [TopologicalSpace Z] {B : RiemannAtlas Z}
    {f : Z → X} (i : I) (hf : RiemannAnalyticMap B (A.atlas i) f)
    (hs : ∀ z, f z ∈ (A.sheet i).source) :
    RiemannAnalyticMap B A.glued (A.sheet i ∘ f) := by
  apply (riemannAnalyticMap_iff_locally _ _ _).mpr
  refine ⟨(A.sheet i).continuousOn.comp_continuous hf.continuous hs, fun z => ?_⟩
  obtain ⟨c, hc, hz, d, hd, hy, ha⟩ := ((riemannAnalyticMap_iff_locally _ _ _).mp hf).2 z
  refine ⟨c, hc, hz, (A.sheet i).symm.trans d, Or.inl ⟨i, d, hd, rfl⟩,
    ⟨(A.sheet i).map_source (hs z), ?_⟩, ?_⟩
  · change (A.sheet i).symm (A.sheet i (f z)) ∈ d.source
    rwa [(A.sheet i).left_inv (hs z)]
  · apply ha.congr
    exact Eventually.of_forall fun w => congrArg d ((A.sheet i).left_inv (hs (c.symm w))).symm

end AnalyticSeamAtlas


end LowDimensionalTopology.Geometry.Surfaces
