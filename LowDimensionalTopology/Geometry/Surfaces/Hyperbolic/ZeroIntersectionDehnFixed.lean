/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsTwistData
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassAction
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientCoreTraceHomotopy
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAnnulusCoreStraightening

/-! A zero geometric intersection forces every full annular twist power to fix the free class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR hGeom


/-- The minimizing disjoint pair can be chosen with the prescribed first trace.
Shrink the given annulus off the second trace. Either sign of the smaller
twist fixes the second representative pointwise. -/
theorem zeroIntersectionDehnClassesFixed :
    ZeroIntersectionDehnClassesFixed R hg hR hGeom := by
  let := R.toRiemannSurface.t2Space
  intro core A hA hAo a ha hcore b hzero
  obtain ⟨p, q, hp, hq, hfin, hcount⟩ :=
    exists_geometricIntersectionNumber_minimizers R hg hR hGeom core.freeClass b
  obtain ⟨e, he, hpe⟩ := exists_homotopic_id_homeomorph_matching_circle R hg hR p core hp
  let r := q.mapHomeomorph e
  have hr : r.freeClass = b :=
    (essentialSimpleFreeClassEquiv_apply_eq_of_homotopic (e := e) (f := Homeomorph.refl X)
      he q.freeClass).trans ((essentialSimpleFreeClassEquiv_refl_apply _).trans hq)
  have hBo : IsOpen (range r.val)ᶜ := (isCompact_range r.val.continuous).isClosed.isOpen_compl
  have hcoreB : range (fun s => A (s, a)) ⊆ (range r.val)ᶜ := by
    rw [hcore, ← hpe]
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz⟩
    have hzx : q.val z = x := e.injective hz
    have : 0 < (range p.val ∩ range q.val).ncard :=
      (Set.ncard_pos hfin).mpr ⟨x, hx, z, hzx⟩
    exact this.ne' (hcount.trans hzero)
  obtain ⟨c, d, h0c, hca, had, hd1, hsubB⟩ :=
    exists_annulus_subband_in_open A hA a ha _ hBo hcoreB
  have hcd : c < d := hca.trans had
  let A' : Circle × I → X := A ∘ annulusSubband c d
  have hA' : Topology.IsClosedEmbedding A' :=
    hA.comp (annulusSubband_isClosedEmbedding c d hcd)
  have hA'o : IsOpen (A' '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) :=
    annulusSubband_open_interior A hA hAo c d h0c hcd hd1
  obtain ⟨u, hu, humap⟩ := annulusSubband_exists_parameter c d hcd a hca.le had.le
  have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    rw [hu]
    change (c : ℝ) < (a : ℝ) at hca
    change (a : ℝ) < (d : ℝ) at had
    have hdpos : 0 < (d : ℝ) - (c : ℝ) := by linarith
    exact ⟨div_pos (sub_pos.mpr hca) hdpos, (div_lt_one hdpos).mpr (by linarith)⟩
  have htrace : range (fun s => A' (s, u)) = range (fun s => A (s, a)) := by
    congr 1
    funext s
    exact congrArg A (humap s)
  let S := dehnAmbientHomeomorph A' hA' hA'o
  let T := dehnAmbientHomeomorph A hA hAo
  have hS (z : Circle) : S (r.val z) = r.val z :=
    dehnAmbientHomeomorph_apply_not_mem A' hA' hA'o
      (fun h => hsubB h (mem_range_self z))
  have hfixed (f : X ≃ₜ X) (hf : ∀ z, f (r.val z) = r.val z) :
      essentialSimpleFreeClassEquiv f b = b := by
    rw [← hr]
    change (r.mapHomeomorph f).freeClass = r.freeClass
    have hh : (r.mapHomeomorph f).val = r.val := ContinuousMap.ext hf
    apply (EssentialSimpleCircle.freeClass_eq_iff _ _).mpr
    rw [hh]
    exact Or.inl (ContinuousMap.Homotopic.refl _)
  have hT : essentialSimpleFreeClassEquiv T b = b := by
    rcases dehnAmbientHomeomorph_homotopic_or_symm_of_core_trace_eq
      A A' hA hA' hAo hA'o a u ha huI htrace.symm with h | h
    · exact (essentialSimpleFreeClassEquiv_apply_eq_of_homotopic
        (e := T) (f := S) h b).trans (hfixed S hS)
    · exact (essentialSimpleFreeClassEquiv_apply_eq_of_homotopic
        (e := T) (f := S.symm) h b).trans (hfixed S.symm fun z =>
          S.injective ((S.apply_symm_apply _).trans (hS z).symm))
  intro n
  change essentialSimpleFreeClassEquiv (T ^ n) b = b
  induction n with
  | zero =>
    rw [pow_zero]
    exact essentialSimpleFreeClassEquiv_refl_apply _
  | succ n ih =>
    rw [pow_succ]
    change essentialSimpleFreeClassEquiv (T.trans (T ^ n)) b = b
    rw [essentialSimpleFreeClassEquiv_trans_apply, hT, ih]

end LowDimensionalTopology.Geometry.Surfaces
