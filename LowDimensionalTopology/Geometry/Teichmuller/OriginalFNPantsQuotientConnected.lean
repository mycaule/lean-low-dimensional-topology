/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceFiniteQuotient
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionTransport
public import Mathlib.Topology.Connected.Clopen

/-! Connectedness of actual pants quotients depends only on the original
piece labels and cuff incidence. The source quotient is the reconstructed
original reference; no connectedness certificate for the target is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Transfer preconnectedness through the SAME labelled boundary incidence.
The two systems may have completely different actual pieces and cuff maps. -/
theorem finiteBoundaryPairing_preconnected_of_same_piece_labels
    {A I B : Type*} [TopologicalSpace B] [Nonempty B]
    (Core₀ Core₁ : A → Type*)
    [∀ a, TopologicalSpace (Core₀ a)] [∀ a, TopologicalSpace (Core₁ a)]
    [∀ a, Nonempty (Core₀ a)] [∀ a, ConnectedSpace (Core₁ a)]
    (f₀ : I → C(B, Σ a, Core₀ a)) (f₁ : I → C(B, Σ a, Core₁ a))
    (hf₀ : Function.Injective (fun p : I × B => f₀ p.1 p.2))
    (hf₁ : Function.Injective (fun p : I × B => f₁ p.1 p.2))
    (σ : I → I) (hσ : Function.Involutive σ)
    (tag : I → A)
    (htag₀ : ∀ i t, (f₀ i t).1 = tag i)
    (htag₁ : ∀ i t, (f₁ i t).1 = tag i)
    [PreconnectedSpace (Quotient (finiteBoundaryPairingSetoid f₀ hf₀ σ hσ))] :
    PreconnectedSpace (Quotient (finiteBoundaryPairingSetoid f₁ hf₁ σ hσ)) := by
  classical
  let S₀ := finiteBoundaryPairingSetoid f₀ hf₀ σ hσ
  let S₁ := finiteBoundaryPairingSetoid f₁ hf₁ σ hσ
  let q₀ := Quotient.mk S₀
  let q₁ := Quotient.mk S₁
  apply preconnectedSpace_of_forall_constant
  intro v hv x y
  let θ : A → Bool := fun a => v (q₁ ⟨a, Classical.choice (inferInstance : Nonempty (Core₁ a))⟩)
  have hθ (p : Σ a, Core₁ a) : v (q₁ p) = θ p.1 := by
    exact ((hv.comp continuous_quotient_mk').comp continuous_sigmaMk).isConst_of_preconnectedSpace
      p.2 (Classical.choice (inferInstance : Nonempty (Core₁ p.1)))
  have hpair (i : I) : θ (tag i) = θ (tag (σ i)) := by
    let t : B := Classical.choice inferInstance
    have hq : q₁ (f₁ i t) = q₁ (f₁ (σ i) t) :=
      Quotient.sound (Or.inr ⟨i, t, rfl, rfl⟩)
    have he := (hθ (f₁ i t)).symm.trans ((congrArg v hq).trans (hθ (f₁ (σ i) t)))
    simpa only [htag₁] using he
  let w : (Σ a, Core₀ a) → Bool := fun p => θ p.1
  have hw : Continuous w := continuous_sigma_iff.mpr (fun a => by
    change Continuous (fun _ : Core₀ a => θ a)
    exact continuous_const)
  have hrespect : ∀ p q, S₀.r p q → w p = w q := by
    rintro p q (rfl | ⟨i, t, rfl, rfl⟩)
    · rfl
    · change θ (f₀ i t).1 = θ (f₀ (σ i) t).1
      simpa only [htag₀] using hpair i
  let W : Quotient S₀ → Bool := Quotient.lift w hrespect
  have hW : Continuous W := hw.quotient_lift hrespect
  have hconst := hW.isConst_of_preconnectedSpace
  induction x using Quotient.inductionOn with | _ p =>
    induction y using Quotient.inductionOn with | _ q =>
      have he := hconst
        (q₀ ⟨p.1, Classical.choice (inferInstance : Nonempty (Core₀ p.1))⟩)
        (q₀ ⟨q.1, Classical.choice (inferInstance : Nonempty (Core₀ q.1))⟩)
      exact (hθ p).trans (he.trans (hθ q).symm)

open Surfaces Hyperbolic

/-- Any actual geodesic pants system with the original reference incidence
has connected finite cuff quotient. Its actual boundary maps are arbitrary;
the original reference reconstruction supplies the source connectedness. -/
theorem OriginalFNRealization.originalGeodesicPantsGluing_connected
    {X : Type} [TopologicalSpace X] {R₀ : ClosedRiemannSurface X}
    {M₀ : HyperbolicSurfaceModel R₀.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M₀ inc)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (hpants : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve) :
    ConnectedSpace (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) := by
  classical
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let (a : Fin (2 * g - 2)) : T2Space (D.pants a).Extension := (D.pants a).riemannSurface.t2Space
  let (a : Fin (2 * g - 2)) : ConnectedSpace (closure (U a)) :=
    Subtype.connectedSpace (hpants a).isPathConnected.isConnected.closure
  let (a : Fin (2 * g - 2)) : ConnectedSpace (closure (D.pants a).kernel) :=
    Subtype.connectedSpace (D.pants a).kernel_isHyperbolicPairOfPants.isPathConnected.isConnected.closure
  let : ConnectedSpace (Quotient D.referenceFinitePantsSetoid) :=
    D.referenceFinitePantsReconstructionHomeomorph.connectedSpace_iff.mpr R₀.connectedSpace
  let β := fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i)
  let hβ := fun a i => originalPantsCuffParameter_injective (U a) (q a i) (htrace a i) (hsimple a i)
  let hδ := originalPantsCuffParameter_disjoint R M U q htrace hdis
  let H₁ := originalPantsCoreBoundaryMap inc R M U q htrace H
  let β₀ := D.referenceCuffParameter
  let hβ₀ := fun a i => originalPantsCuffParameter_injective
    (D.pants a).kernel ((D.pants a).cuff i) (D.reference_cuff_trace a i) ((D.pants a).simple i)
  let hδ₀ := originalPantsCuffParameter_disjoint (fun a => (D.pants a).riemannSurface)
    (fun a => (D.pants a).model) (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
    D.reference_cuff_trace D.reference_cuffs_disjoint
  let : PreconnectedSpace (Quotient (finiteBoundaryPairingSetoid
      (finitePants_pairEmbedding inc _ β₀ hβ₀ D.referenceCoreBoundaryMap)
      (finitePants_pairEmbedding_injective inc _ β₀ hβ₀ hδ₀ D.referenceCoreBoundaryMap)
      finitePants_otherSide finitePants_otherSide_involutive)) := by
    change PreconnectedSpace (Quotient D.referenceFinitePantsSetoid)
    infer_instance
  have hpre : PreconnectedSpace (Quotient
      (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) := by
    exact finiteBoundaryPairing_preconnected_of_same_piece_labels
      (fun a => closure (D.pants a).kernel) (fun a => closure (U a))
      (finitePants_pairEmbedding inc _ β₀ hβ₀ D.referenceCoreBoundaryMap)
      (finitePants_pairEmbedding inc _ β hβ H₁)
      (finitePants_pairEmbedding_injective inc _ β₀ hβ₀ hδ₀ D.referenceCoreBoundaryMap)
      (finitePants_pairEmbedding_injective inc _ β hβ hδ H₁)
      finitePants_otherSide finitePants_otherSide_involutive
      (fun s => (inc.copy s).1) (fun _ _ => rfl) (fun _ _ => rfl)
  let := hpre
  obtain ⟨z⟩ := (inferInstance : Nonempty (Quotient D.referenceFinitePantsSetoid))
  obtain ⟨p, _hp⟩ := Quotient.exists_rep z
  have hn : Nonempty (Quotient
      (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) :=
    ⟨Quotient.mk _ ⟨p.1, Classical.choice (inferInstance : Nonempty (closure (U p.1)))⟩⟩
  exact { toPreconnectedSpace := hpre, toNonempty := hn }

end LowDimensionalTopology.Geometry.Teichmuller
