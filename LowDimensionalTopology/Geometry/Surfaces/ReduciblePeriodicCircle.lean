/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.AdmissibleCurveClassCriterion
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy

/-! A reducible homeomorphism has a genuinely periodic oriented essential circle class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces


theorem exists_periodic_essential_circle_of_isReducible
    {X : Type} [TopologicalSpace X] [T2Space X] (f h : X ≃ₜ X) (hf : IsReducible f)
    (hfh : ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) :
    ∃ (c : EssentialSimpleCircle X) (n : ℕ), 0 < n ∧
      ((ContinuousMap.ofClass (h ^ n)).comp c.1).Homotopic c.1 := by
  obtain ⟨C, hC⟩ := exists_preserved_admissibleFreeClasses_of_isReducible
    Auxiliary.Topology.circleHomeomorphHomotopyDichotomy h ((isReducible_congr hfh).mp hf)
  obtain ⟨c, hc⟩ := C.nonempty
  have hstep (x) (hx : x ∈ C.freeClasses) : essentialSimpleFreeClassEquiv h x ∈ C.freeClasses :=
    hC ▸ mem_image_of_mem _ hx
  have hcomp (n i : ℕ) : (c.mapHomeomorph (h ^ i)).mapHomeomorph (h ^ n) =
      c.mapHomeomorph (h ^ (n + i)) := by
    rw [pow_add]
    rfl
  have hall (i : ℕ) : (c.mapHomeomorph (h ^ i)).freeClass ∈ C.freeClasses := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact ⟨⟨c, hc⟩, rfl⟩
    | succ i ih =>
      rw [Nat.add_comm, ← hcomp, pow_one]
      exact hstep _ ih
  have hfinite : C.freeClasses.Finite := finite_range _
  let := hfinite.to_subtype
  let orbit (n : ℕ) : C.freeClasses := ⟨_, hall n⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ orbit i = orbit j := by
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact ⟨i, j, h', heq⟩
    · exact ⟨j, i, h', heq.symm⟩
  let d := c.mapHomeomorph (h ^ i)
  let n := j - i
  have hn : 0 < n := Nat.sub_pos_of_lt hij
  have hfix : (d.mapHomeomorph (h ^ n)).freeClass = d.freeClass := by
    rw [show d.mapHomeomorph (h ^ n) = _ from hcomp n i, show n + i = j from Nat.sub_add_cancel hij.le]
    exact congrArg Subtype.val heq.symm
  rcases (EssentialSimpleCircle.freeClass_eq_iff _ _).mp hfix with ht | ht
  · exact ⟨d, n, hn, ht⟩
  · refine ⟨d, n + n, by omega, ?_⟩
    have ht' : ((ContinuousMap.ofClass (h ^ n)).comp d.1).Homotopic (d.1.comp circleReversal) := ht
    have hr := ht'.comp (ContinuousMap.Homotopic.refl circleReversal)
    rw [comp_circleReversal_twice] at hr
    rw [pow_add]
    exact ((ContinuousMap.Homotopic.refl (ContinuousMap.ofClass (h ^ n))).comp ht').trans hr


end LowDimensionalTopology.Geometry.Surfaces
