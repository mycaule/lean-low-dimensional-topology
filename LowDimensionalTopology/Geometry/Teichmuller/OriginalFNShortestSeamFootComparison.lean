/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNProjectedCuffPhase

/-! The old selected seam and another actual shortest seam in the same
intrinsic copy give global feet an integer half-period apart. The other
endpoint cuff may differ from the prescribed incidence choice. All old
seam conditions come from the original FN realization record. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
  {inc : OriginalFNCuffIncidence g}

/-- Compare the actual selected old foot with the projected start of any
other given shortest seam in the same original intrinsic copy. Its other
cuff may differ from the old incidence choice. All old seam hypotheses are
read from the actual FN record, and no equality of seam paths is assumed. -/
theorem OriginalFNRealization.foot_phase_sq_eq_one_of_shortest_seam
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2)
    (k : Fin 3) (hk : (inc.copy s).2 ≠ k)
    (p : HyperbolicSurfaceC1CurvePiece (D.pants (inc.copy s).1).model)
    (hp₀ : p.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve)
    (hp₁ : p.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve)
    (hmin : ∀ r : RiemannSurfaceRectifiableCurvePiece (D.pants (inc.copy s).1).riemannSurface,
      range r.curve ⊆ closure (D.pants (inc.copy s).1).kernel →
      r.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve →
      r.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve →
        ENNReal.ofReal p.length ≤ (D.pants (inc.copy s).1).model.rectifiableCurveLength r)
    (c : range (D.cuff s.1).curve)
    (hc : c.val = (D.pants (inc.copy s).1).projection (p.curve 0)) :
    originalCuffTwistPhase (D.cuff s.1) (D.simple s.1) (D.foot s) c ^ 2 = 1 := by
  have hq := D.simple (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1
  have h := (D.pants (inc.copy s).1).projected_shortest_c1_seam_feet_phase_sq_eq_one
    (inc.copy s).2 (inc.other s) k (inc.other_ne s).symm hk hq
    (D.seam s) p (D.seam_start s) (D.seam_end s) hp₀ hp₁ (D.seam_minimal s) hmin
  have hs : (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1 = s.1 :=
    congrArg Prod.fst (inc.copy.symm_apply_apply s)
  let a := (D.pants (inc.copy s).1).cuffMap (inc.copy s).2
    ⟨(D.seam s).curve 0, D.seam_start s⟩
  let b := (D.pants (inc.copy s).1).cuffMap (inc.copy s).2 ⟨p.curve 0, hp₀⟩
  have hcurve (t : ℝ) : (D.cuff s.1).curve t =
      (D.cuff (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1).curve t :=
    congrArg (fun j => (D.cuff j).curve t) hs.symm
  have hphase := (originalCuffTwistPhase_of_covering_isometry
    (D.cuff (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1) (D.cuff s.1)
    hq (D.simple s.1) id (IsometryEquiv.refl ℍ) (fun _ => rfl) hcurve).2 a b
  have ha : originalCuffMappedFoot _ _ id hcurve a = D.foot s := by
    apply Subtype.ext
    exact (D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 _
  have hb : originalCuffMappedFoot _ _ id hcurve b = c := by
    apply Subtype.ext
    exact ((D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 _).trans hc.symm
  rw [ha, hb] at hphase
  rw [hphase]
  exact h

end LowDimensionalTopology.Geometry.Teichmuller
