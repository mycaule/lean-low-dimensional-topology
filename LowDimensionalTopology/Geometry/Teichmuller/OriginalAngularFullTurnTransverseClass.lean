/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnSelfMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSignedDehnLengthShiftFromSelfMarking
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientCoreTraceHomotopy

/-! Identify the annular core and the induced free class of a full turn. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}

theorem originalFN_annulus_core_trace {q : OriginalClosedGeodesic M}
    (A : OriginalFNCuffAnnulus q) :
    range (fun a => A.map (a, A.coreHeight)) = range q.curve := by
  rw [show (fun a => A.map (a, A.coreHeight)) = originalFNCuffCircle q from funext A.core_eq]
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨r, hr⟩ := Quotient.mk_surjective (e.symm a)
    refine ⟨r, ?_⟩
    change q.curve r = (q.periodic.lift : AddCircle (1 : ℝ) → X) (e.symm a)
    rw [← hr]
    rfl
  · rintro ⟨r, rfl⟩
    refine ⟨e r, ?_⟩
    change (q.periodic.lift : AddCircle (1 : ℝ) → X) (e.symm (e r)) = _
    rw [e.symm_apply_apply]
    rfl

/-- Leave either sign possible for the parameterization of the annulus.
The class of the specified second transverse geodesic is retained. -/
theorem originalFN_full_turn_transverse_class
    {D₀ : OriginalFNRealization M inc} (B : OriginalFNThreeBlockData D₀)
    (j : Fin (3*g-3)) (C f : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass C.symm))
    (hclass : ContinuousMap.Homotopic (ContinuousMap.ofClass (B.annulus j).twist)
        (ContinuousMap.ofClass C) ∨
      ContinuousMap.Homotopic (ContinuousMap.ofClass (B.annulus j).twist)
        (ContinuousMap.ofClass C.symm)) :
    LiZhongQC.FreelyHomotopic
      ⟨f (B.tau0 j).toLoop.1, (B.tau0 j).toLoop.2.map f.continuous⟩ (B.tau1 j).toLoop ∨
    LiZhongQC.FreelyHomotopic
      ⟨f.symm (B.tau0 j).toLoop.1, (B.tau0 j).toLoop.2.map f.symm.continuous⟩
        (B.tau1 j).toLoop := by
  rcases hclass with h | h
  · right
    exact LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_homotopic
      ((homotopic_homeomorph_symm hhom).trans h.symm) _) (B.dehn_class j)
  · left
    exact LiZhongQC.s30b_fh_trans
      (LiZhongQC.s30b_fh_of_homotopic (hhom.trans h.symm) _) (B.dehn_class j)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
