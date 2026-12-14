/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGeodesicPantsQuotient

/-! The actual finite pants quotient retains one embedded full cuff per
global label. Its two local occurrences, including self-gluing, have exactly
the same image and no distinct global cuff images intersect. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

section Paired
variable {g : ℕ} {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    (f : (Fin (3 * g - 3) × Fin 2) → C(B, Z))
    (hf : Function.Injective (fun p : (Fin (3 * g - 3) × Fin 2) × B => f p.1 p.2))

/-- The same literal quotient projection on the first occurrence of each cuff. -/
def finitePairedCuffMap (j : Fin (3 * g - 3)) :
    C(B, Quotient (finiteBoundaryPairingSetoid f hf finitePants_otherSide
      finitePants_otherSide_involutive)) :=
  ⟨fun t => Quotient.mk _ (f (j, 0) t), continuous_quot_mk.comp (f (j, 0)).continuous⟩

/-- Complete cuff parameters remain jointly injective across all global labels. -/
theorem finitePairedCuffMap_jointly_injective :
    Function.Injective (fun p : Fin (3 * g - 3) × B => finitePairedCuffMap f hf p.1 p.2) := by
  rintro ⟨j, t⟩ ⟨k, u⟩ he
  rcases Quotient.eq.mp he with h | ⟨i, v, hj, hk⟩
  · have hp := @hf ((j, 0), t) ((k, 0), u) h
    exact Prod.ext (congrArg (fun p => p.1.1) hp)
      (congrArg (fun p : (Fin (3 * g - 3) × Fin 2) × B => p.2) hp)
  · have hp := @hf ((j, 0), t) (i, v) hj
    have hq := @hf ((k, 0), u) (finitePants_otherSide i, v) hk
    exact Prod.ext
      ((congrArg (fun p => p.1.1) hp).trans (congrArg (fun p => p.1.1) hq).symm)
      ((congrArg Prod.snd hp).trans (congrArg Prod.snd hq).symm)

/-- Each global cuff is embedded with its entire original period retained. -/
theorem finitePairedCuffMap_injective (j : Fin (3 * g - 3)) :
    Function.Injective (finitePairedCuffMap f hf j) := by
  intro t u he
  exact congrArg Prod.snd (finitePairedCuffMap_jointly_injective f hf (a₁ := (j, t))
    (a₂ := (j, u)) he)

/-- Distinct global cuff traces cannot meet in the actual quotient. -/
theorem finitePairedCuffMap_pairwise_disjoint :
    Pairwise (fun j k => Disjoint (range (finitePairedCuffMap f hf j))
      (range (finitePairedCuffMap f hf k))) := by
  intro j k hjk
  apply disjoint_left.mpr
  rintro x ⟨t, ht⟩ ⟨u, hu⟩
  exact hjk (congrArg Prod.fst (finitePairedCuffMap_jointly_injective f hf
    (a₁ := (j, t)) (a₂ := (k, u)) (ht.trans hu.symm)))

/-- The second occurrence is identified pointwise, with no change of the
shared parameter and no extra identifications. -/
theorem finitePairedCuffMap_second (j : Fin (3 * g - 3)) (t : B) :
    Quotient.mk (finiteBoundaryPairingSetoid f hf finitePants_otherSide
      finitePants_otherSide_involutive) (f (j, 1) t) = finitePairedCuffMap f hf j t := by
  apply Quotient.sound
  exact Or.inr ⟨(j, 1), t, rfl, by simp only [finitePants_otherSide, Equiv.swap_apply_right]⟩
end Paired

section Actual
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)

local notation "Q" => Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)

/-- The actual original first-copy cuff trace maps to the literal quotient. -/
def originalGeodesicPantsQuotientCuff (j : Fin (3 * g - 3)) :
    C(range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve, Q) :=
  ⟨fun z => Quotient.mk _ ⟨(inc.copy (j, 0)).1, ⟨z.val, htrace _ _ z.property⟩⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))⟩

/-- All actual first-copy cuff traces are jointly injective in the finite quotient. -/
theorem originalGeodesicPantsQuotientCuff_jointly_injective :
    Function.Injective (fun p : Σ j, range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve =>
      originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H p.1 p.2) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let β := fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i)
  let hβ := fun a i => originalPantsCuffParameter_injective (U a) (q a i) (htrace a i) (hsimple a i)
  let Hb := originalPantsCoreBoundaryMap inc R M U q htrace H
  let f := finitePants_pairEmbedding inc (fun a => closure (U a)) β hβ Hb
  let hf := finitePants_pairEmbedding_injective inc (fun a => closure (U a)) β hβ
    (originalPantsCuffParameter_disjoint R M U q htrace hdis) Hb
  rintro ⟨j, z⟩ ⟨k, w⟩ he
  obtain ⟨t, ht⟩ := z.property
  obtain ⟨u, hu⟩ := w.property
  have hzt : originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H j z =
      finitePairedCuffMap f hf j (t : AddCircle (1 : ℝ)) := by
    apply congrArg (Quotient.mk _)
    apply congrArg (Sigma.mk (inc.copy (j, 0)).1)
    exact Subtype.ext ht.symm
  have hwu : originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H k w =
      finitePairedCuffMap f hf k (u : AddCircle (1 : ℝ)) := by
    apply congrArg (Quotient.mk _)
    apply congrArg (Sigma.mk (inc.copy (k, 0)).1)
    exact Subtype.ext hu.symm
  have he' := finitePairedCuffMap_jointly_injective f hf
    (a₁ := (j, (t : AddCircle (1 : ℝ)))) (a₂ := (k, (u : AddCircle (1 : ℝ))))
    (hzt.symm.trans (he.trans hwu))
  have hjk := congrArg Prod.fst he'
  cases hjk
  have hp := congrArg Prod.snd he'
  have hzw : z = w := Subtype.ext (ht.symm.trans
    ((congrArg ((q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).periodic.lift) hp).trans hu))
  cases hzw
  rfl

/-- Each actual full cuff trace embeds injectively into the same quotient. -/
theorem originalGeodesicPantsQuotientCuff_injective (j : Fin (3 * g - 3)) :
    Function.Injective (originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H j) := by
  intro z w he
  exact eq_of_heq (Sigma.mk.inj_iff.mp
    (originalGeodesicPantsQuotientCuff_jointly_injective inc R M U q htrace hsimple hdis H
      (a₁ := ⟨j, z⟩) (a₂ := ⟨j, w⟩) he)).2

/-- Actual distinct global cuff images are disjoint, also for self-gluing. -/
theorem originalGeodesicPantsQuotientCuff_pairwise_disjoint :
    Pairwise (fun j k => Disjoint
      (range (originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H j))
      (range (originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H k))) := by
  intro j k hjk
  apply disjoint_left.mpr
  rintro x ⟨z, hz⟩ ⟨w, hw⟩
  exact hjk (congrArg Sigma.fst
    (originalGeodesicPantsQuotientCuff_jointly_injective inc R M U q htrace hsimple hdis H
      (a₁ := ⟨j, z⟩) (a₂ := ⟨k, w⟩) (hz.trans hw.symm)))

/-- Actual compact full cuff traces are closed embedded circles in the
same compact Hausdorff finite quotient. -/
theorem originalGeodesicPantsQuotientCuff_isClosedEmbedding
    (hcompact : ∀ a, IsCompact (closure (U a))) (j : Fin (3 * g - 3)) :
    IsClosedEmbedding (originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H j) := by
  let : T2Space Q := (originalGeodesicPantsGluing_compact_t2 inc R M U q htrace hsimple hdis H hcompact).2
  let : CompactSpace (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve) :=
    isCompact_iff_compactSpace.mp (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).isCompact_trace
  exact (originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H j).continuous.isClosedEmbedding
    (originalGeodesicPantsQuotientCuff_injective inc R M U q htrace hsimple hdis H j)

/-- The same prescribed H identifies the two original cuff traces pointwise. -/
theorem originalGeodesicPantsQuotientCuff_second (j : Fin (3 * g - 3))
    (z : range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve) :
    Quotient.mk (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)
      ⟨(inc.copy (j, 1)).1, ⟨(H j z).val, htrace _ _ (H j z).property⟩⟩ =
      originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H j z :=
  (originalGeodesicPantsGluing_pairs_boundary inc R M U q htrace hsimple hdis H j z).symm

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
