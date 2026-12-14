/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PlanarLiftClosedAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleBoundaryWedge

/-! A planar cover in which a single traversal closes suffices to
construct the literal parametrized collar downstairs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open scoped unitInterval
open HandlePresentation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {c : Circle → X}

/-- A closed collar with the given circle as an exact interior level. -/
def HasClosedCircleAnnulus (c : Circle → X) : Prop :=
  ∃ e : Circle × I → X, IsClosedEmbedding e ∧
    IsOpen (e '' {q : Circle × I | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}) ∧
    ∃ t : I, (0 < (t : ℝ) ∧ (t : ℝ) < 1) ∧ ∀ z : Circle, e (z, t) = c z

/-- Lift one actual traversal, retaining the endpoints in one fibre. -/
theorem exists_circle_connector (hc : Continuous c) (p : Y → X)
    (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ∃ v : C(I, Y), (∀ t, p (v t) = c (circleParameter t)) ∧ p (v 0) = p (v 1) := by
  have hθ : Continuous circleParameter :=
    (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
      (continuous_quotient_mk'.comp continuous_subtype_val)
  let w : C(I, X) := ⟨c ∘ circleParameter, hc.comp hθ⟩
  obtain ⟨y, hy⟩ := hs (w 0)
  obtain ⟨v, hv, _⟩ := hp.exists_path_lifts w y hy.symm
  have hh : ∀ t, p (v t) = c (circleParameter t) := fun t => congrFun hv t
  exact ⟨v, hh, by rw [hh, hh, circleParameter_zero, circleParameter_one]⟩

theorem hasClosedCircleAnnulus_of_planar_connector [T2Space X] (hc : IsEmbedding c)
    (p : Y → X) (hp : IsLocalHomeomorph p)
    (F : Y → ℂ) (hF : IsOpenEmbedding F)
    (v : C(I, Y)) (hv : ∀ t, p (v t) = c (circleParameter t)) (h01 : v 0 = v 1) :
    HasClosedCircleAnnulus c := by
  let f : C(ℝ, Y) := v.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
  have hf (t : I) : f t.val = v t := by
    change v (Set.projIcc 0 1 zero_le_one t.val) = v t
    rw [Set.projIcc_of_mem zero_le_one t.property]
  have hend : f 0 = f 1 := (hf 0).trans (h01.trans (hf 1).symm)
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let u := AddCircle.liftIco (1 : ℝ) 0 f ∘ e.symm
  have hu : Continuous u :=
    (AddCircle.liftIco_zero_continuous hend f.continuous.continuousOn).comp e.symm.continuous
  apply exists_closed_annulus_of_planar_lift hc p hp F hF u hu
  intro z
  obtain ⟨t, ht, rfl⟩ := circleParameter_representative z
  change p (AddCircle.liftIco (1 : ℝ) 0 f (e.symm (e t.val))) = _
  rw [e.symm_apply_apply, AddCircle.liftIco_zero_coe_apply
    (show t.val ∈ Ico (0 : ℝ) 1 from ⟨t.property.1, ht⟩), hf, hv]


end LowDimensionalTopology.Geometry.Surfaces
