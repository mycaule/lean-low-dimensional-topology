/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamFootComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorPhaseComparison

/-! The actual mirror realization constructs all half-period foot
comparisons from the source relabeling isometry and the projection-preserving
mirror map. Together with the actual cuff clocks and copy permutation this
proves doubled-phase inversion. Cover isometries and shortest image seams
are produced internally; none are additional phase-law certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- The actual mirror construction supplies its own half-period foot
comparisons. The source relabeling isometry transports the given shortest
seam, and the genuine projection square identifies its start with the
actual new foot. Neither an image-seam certificate nor commutation of the
source relabeling with the ambient projection is assumed. -/
theorem OriginalFNMirrorConstruction.exists_actual_feet_halfperiods
    (D : OriginalFNRealization M inc)
    (N : HyperbolicSurfaceModel
      (GeneralQC.originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    (target : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (perm : Fin (2 * g - 2) → Equiv.Perm (Fin 3))
    (C : OriginalFNMirrorConstruction D N target perm)
    (sideAction : Equiv.Perm (Fin (3 * g - 3) × Fin 2))
    (hfirst : ∀ s, (sideAction s).1 = s.1)
    (hcopy : ∀ s, inc.copy (sideAction s) =
      ((inc.copy s).1, perm (inc.copy s).1 (inc.copy s).2)) :
    ∃ feet : ∀ s : Fin (3 * g - 3) × Fin 2, range (D.cuff s.1).curve,
      (∀ s, (feet s).val = (C.realization.foot s).val) ∧
      ∀ s, originalCuffTwistPhase (D.cuff s.1) (D.simple s.1)
        (D.foot (s.1, (sideAction s).2)) (feet s) ^ 2 = 1 := by
  classical
  have hsingle (s : Fin (3 * g - 3) × Fin 2) :
      ∃ c : range (D.cuff s.1).curve,
        c.val = (C.realization.foot s).val ∧
        originalCuffTwistPhase (D.cuff s.1) (D.simple s.1)
          (D.foot (s.1, (sideAction s).2)) c ^ 2 = 1 := by
    let a := (inc.copy s).1
    let i := (inc.copy s).2
    let t : Fin (3 * g - 3) × Fin 2 := (s.1, (sideAction s).2)
    let k := perm a (inc.other s)
    have ht : t = sideAction s := Prod.ext (hfirst s).symm rfl
    have hct : inc.copy t = (a, perm a i) := ht ▸ hcopy s
    have hpdata :
        ∃ p : HyperbolicSurfaceC1CurvePiece (D.pants (inc.copy t).1).model,
          p.curve 0 ∈ range ((D.pants (inc.copy t).1).cuff (inc.copy t).2).curve ∧
          p.curve 1 ∈ range ((D.pants (inc.copy t).1).cuff k).curve ∧
          (∀ r : RiemannSurfaceRectifiableCurvePiece (D.pants (inc.copy t).1).riemannSurface,
            range r.curve ⊆ closure (D.pants (inc.copy t).1).kernel →
            r.curve 0 ∈ range ((D.pants (inc.copy t).1).cuff (inc.copy t).2).curve →
            r.curve 1 ∈ range ((D.pants (inc.copy t).1).cuff k).curve →
              ENNReal.ofReal p.length ≤ (D.pants (inc.copy t).1).model.rectifiableCurveLength r) ∧
          (C.realization.foot s).val = (D.pants (inc.copy t).1).projection (p.curve 0) := by
      rw [hct]
      dsimp only [Prod.fst, Prod.snd]
      obtain ⟨p, hp, _hlen, hmin⟩ :=
        (D.pants a).model.exists_c1_shortest_image_of_covering_isometry (D.pants a).model
          (C.relabel a) (hSLIsometry (C.relabel_matrix a)) (C.relabel_cover a)
          (D.pants a).kernel (range ((D.pants a).cuff i).curve)
          (range ((D.pants a).cuff (inc.other s)).curve) (D.seam s) (D.seam_minimal s)
      refine ⟨p, ?_, ?_, ?_, ?_⟩
      · rw [hp, ← C.relabel_cuff a i]
        exact mem_image_of_mem _ (D.seam_start s)
      · rw [hp, ← C.relabel_cuff a (inc.other s)]
        exact mem_image_of_mem _ (D.seam_end s)
      · simpa only [C.relabel_kernel a, C.relabel_cuff a i,
          C.relabel_cuff a (inc.other s)] using hmin
      · change (C.realization.pants a).projection ((C.realization.seam s).curve 0) = _
        rw [C.seam_curve, C.intrinsic_projection, hp]
    obtain ⟨p, hp₀, hp₁, hmin, hval⟩ := hpdata
    have hk : (inc.copy t).2 ≠ k := by
      rw [hct]
      exact (perm a).injective.ne (inc.other_ne s).symm
    have hmem : (C.realization.foot s).val ∈ range (D.cuff s.1).curve := by
      have hm := ((D.pants (inc.copy t).1).cuffMap (inc.copy t).2 ⟨p.curve 0, hp₀⟩).property
      rw [(D.pants (inc.copy t).1).cuffMap_val] at hm
      have hi : (inc.copy.symm ((inc.copy t).1, (inc.copy t).2)).1 = t.1 :=
        congrArg Prod.fst (inc.copy.symm_apply_apply t)
      rw [hi, ← hval] at hm
      exact hm
    let c : range (D.cuff s.1).curve := ⟨(C.realization.foot s).val, hmem⟩
    refine ⟨c, rfl, ?_⟩
    exact D.foot_phase_sq_eq_one_of_shortest_seam t k hk p hp₀ hp₁ hmin c hval
  choose feet hpoint hhalf using hsingle
  exact ⟨feet, hpoint, hhalf⟩

/-- Actual mirror data, literal selected cuff clocks and the actual copy
permutation imply the complete doubled-phase inversion. Its cover isometry
and all half-period foot comparisons are produced inside the proof. -/
theorem OriginalFNMirrorConstruction.phase_sq_eq_inv
    (D : OriginalFNRealization M inc)
    (N : HyperbolicSurfaceModel
      (GeneralQC.originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    (target : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (perm : Fin (2 * g - 2) → Equiv.Perm (Fin 3))
    (C : OriginalFNMirrorConstruction D N target perm)
    (sideAction : Equiv.Perm (Fin (3 * g - 3) × Fin 2))
    (hfirst : ∀ s, (sideAction s).1 = s.1)
    (hcopy : ∀ s, inc.copy (sideAction s) =
      ((inc.copy s).1, perm (inc.copy s).1 (inc.copy s).2))
    (hclock : ∀ j, if sideAction (j, 0) = (j, 0)
      then ∀ t : ℝ, (target j).curve t = (D.cuff j).curve (-t)
      else ∀ t : ℝ, (target j).curve t = (D.cuff j).curve t)
    (j : Fin (3 * g - 3)) : C.realization.phase j ^ 2 = (D.phase j ^ 2)⁻¹ := by
  obtain ⟨feet, hfeet, hhalf⟩ :=
    C.exists_actual_feet_halfperiods D N target perm sideAction hfirst hcopy
  obtain ⟨ι, hcover⟩ := GeneralQC.originalMirror_exists_covering_isometry R M N
  apply D.phase_sq_eq_inv_of_mirror_clock C.realization ι hcover sideAction hfirst feet hfeet
  · intro l s
    simpa only [cuffSideRestriction_apply] using hhalf (l, s)
  · intro l
    rw [C.cuff_eq]
    exact hclock l

end LowDimensionalTopology.Geometry.Teichmuller
