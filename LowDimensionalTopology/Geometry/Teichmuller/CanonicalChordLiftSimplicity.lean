/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The character and equivariant-line arguments are adapted from
Li-Zhong-QC-formalization, commit 1c0d5473c020b66ed5106331a38a61536760b9b2,
LiZhongQC/Lemmas/StdGenGroup.lean and LiZhongQC/Lemmas/StdGenLift.lean.
Here cancellation takes place in the actual deck group of the native covering.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordSimplicity

/-!
# Injectivity and unique meeting of the actual lifted chords

The two exponent characters of the original surface presentation separate the
powers of the prescribed chord decks. Freeness of the actual covering action
then removes all nonzero full-period returns of the lifted curves.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation

private theorem chord_deck_powers_independent {g : ℕ} (i : Fin g) (k l : ℤ)
    (h : ((PresentedGroup.of (Sum.inr i : Fin g ⊕ Fin g) : LiZhongQC.surfaceGroup g)⁻¹) ^ k =
      ((PresentedGroup.of (Sum.inr i : Fin g ⊕ Fin g) : LiZhongQC.surfaceGroup g) *
        PresentedGroup.of (Sum.inl i) * (PresentedGroup.of (Sum.inr i))⁻¹) ^ l) :
    k = 0 ∧ l = 0 := by
  classical
  let A : LiZhongQC.surfaceGroup g := PresentedGroup.of (Sum.inl i)
  let B : LiZhongQC.surfaceGroup g := PresentedGroup.of (Sum.inr i)
  have h' : (B⁻¹) ^ k = (B * A * B⁻¹) ^ l := h
  obtain ⟨χa, hχa⟩ := (LiZhongQC.k22rr_sg_character_eval_bijective g).2
    (fun j => if j = Sum.inl i then (1 : ℂ) else 0)
  obtain ⟨χb, hχb⟩ := (LiZhongQC.k22rr_sg_character_eval_bijective g).2
    (fun j => if j = Sum.inr i then (1 : ℂ) else 0)
  have haA : χa.toMultiplicativeRight A = Multiplicative.ofAdd (1 : ℂ) := by
    exact congrArg Multiplicative.ofAdd (by simpa [A] using congrFun hχa (Sum.inl i))
  have haB : χa.toMultiplicativeRight B = 1 := by
    exact congrArg Multiplicative.ofAdd (by simpa [B] using congrFun hχa (Sum.inr i))
  have hbA : χb.toMultiplicativeRight A = 1 := by
    exact congrArg Multiplicative.ofAdd (by simpa [A] using congrFun hχb (Sum.inl i))
  have hbB : χb.toMultiplicativeRight B = Multiplicative.ofAdd (1 : ℂ) := by
    exact congrArg Multiplicative.ofAdd (by simpa [B] using congrFun hχb (Sum.inr i))
  have ha := congrArg χa.toMultiplicativeRight h'
  have hb := congrArg χb.toMultiplicativeRight h'
  simp only [map_zpow, map_inv, map_mul, haA, haB, inv_one, one_zpow,
    one_mul, mul_one] at ha
  simp only [map_zpow, map_inv, map_mul, hbA, hbB, mul_one, mul_inv_cancel,
    one_zpow] at hb
  have hl : (l : ℂ) = 0 := by
    simpa using (congrArg Multiplicative.toAdd ha).symm
  have hk : -(k : ℂ) = 0 := by
    simpa using congrArg Multiplicative.toAdd hb
  exact ⟨by exact_mod_cast (neg_eq_zero.mp hk), by exact_mod_cast hl⟩

/-- All integer translations of a genuine equivariant line retain the same deck. -/
theorem equivariant_line_zpow {G Y : Type*} [Group G] [MulAction G Y]
    (d : G) (a : ℝ → Y) (hper : ∀ t, a (t + 1) = d • a t) (n : ℤ) (t : ℝ) :
    d ^ n • a t = a (t + (n : ℝ)) := by
  have hstep (s : ℝ) : d • a s = a (s + 1) := (hper s).symm
  have hinv (s : ℝ) : d⁻¹ • a s = a (s - 1) := by
    calc
      d⁻¹ • a s = d⁻¹ • a ((s - 1) + 1) := by rw [sub_add_cancel]
      _ = d⁻¹ • (d • a (s - 1)) := by rw [hper]
      _ = a (s - 1) := inv_smul_smul d _
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_smul, hstep, ih]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    congr 1
    push_cast
    ring

private theorem equivariant_lift_injective
    {G Y X : Type*} [Group G] [MulAction G Y] [IsCancelSMul G Y]
    (p : Y → X) (α : ℝ → X) (a : ℝ → Y) (d : G)
    (hproj : ∀ t, p (a t) = α t) (hper : ∀ t, a (t + 1) = d • a t)
    (hsimple : ∀ s t, α s = α t → ∃ n : ℤ, s = t + n)
    (hpow : ∀ n : ℤ, d ^ n = 1 → n = 0) : Function.Injective a := by
  intro s t hst
  obtain ⟨n, hn⟩ := hsimple s t ((hproj s).symm.trans ((congrArg p hst).trans (hproj t)))
  have hfix : d ^ n • a t = a t := by
    rw [equivariant_line_zpow d a hper, ← hn, hst]
  have hn0 := hpow n (IsCancelSMul.eq_one_of_smul hfix)
  simpa only [hn0, Int.cast_zero, add_zero] using hn

end LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord CanonicalAxisSeparation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The original prescribed chord lifts are injective and have exactly one
meeting, at their common lift of the polygon center. -/
theorem last_chord_lifts_injective_meet (P : NormalizedCanonicalFuchsianModel hg e m)
    (a b : C(ℝ, ℍ)) (h0 : a 0 = b 0)
    (hpa : ∀ t, P.model.halfPlaneCover (a t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (aChord (finalHandle hg)) t))
    (hpb : ∀ t, P.model.halfPlaneCover (b t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (bChord (finalHandle hg)) t))
    (ha : ∀ t, a (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • a t)
    (hb : ∀ t, b (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)) *
      P.matrices (finalHandle hg, (0 : Fin 2)) *
      (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • b t) :
    Function.Injective a ∧ Function.Injective b ∧ ∀ s t, a s = b t → s = 0 ∧ t = 0 := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let i := finalHandle hg
  let A : LiZhongQC.surfaceGroup g := PresentedGroup.of (Sum.inl i)
  let B : LiZhongQC.surfaceGroup g := PresentedGroup.of (Sum.inr i)
  obtain ⟨ρ, hρ⟩ := P.exists_deckMarking
  let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
    P.model.halfPlaneCover_surjective
  let : IsCancelSMul (deck P.model.halfPlaneCover) ℍ := q.isCancelSMul
  let da := ρ (B⁻¹)
  let db := ρ (B * A * B⁻¹)
  have hpowers : ∀ k l : ℤ, da ^ k = db ^ l → k = 0 ∧ l = 0 := by
    intro k l hkl
    apply chord_deck_powers_independent i k l
    apply ρ.injective
    change ρ ((B⁻¹) ^ k) = ρ ((B * A * B⁻¹) ^ l)
    calc
      ρ ((B⁻¹) ^ k) = da ^ k := map_zpow ρ _ _
      _ = db ^ l := hkl
      _ = ρ ((B * A * B⁻¹) ^ l) := (map_zpow ρ _ _).symm
  have hA (z : ℍ) : P.matrices (i, (0 : Fin 2)) • z = ρ A • z := by
    simpa only [edgeLabelEquiv_a, A] using hρ (i, (0 : Fin 2)) z
  have hB (z : ℍ) : P.matrices (i, (1 : Fin 2)) • z = ρ B • z := by
    simpa only [edgeLabelEquiv_b, B] using hρ (i, (1 : Fin 2)) z
  have hBi (z : ℍ) : (P.matrices (i, (1 : Fin 2)))⁻¹ • z = ρ (B⁻¹) • z := by
    apply (MulAction.toPerm (P.matrices (i, (1 : Fin 2)))).injective
    change P.matrices (i, (1 : Fin 2)) • ((P.matrices (i, (1 : Fin 2)))⁻¹ • z) =
      P.matrices (i, (1 : Fin 2)) • (ρ (B⁻¹) • z)
    rw [smul_inv_smul, hB, map_inv]
    exact (smul_inv_smul (ρ B) z).symm
  have hda : ∀ t, a (t + 1) = da • a t := fun t => (ha t).trans (hBi (a t))
  have hdb : ∀ t, b (t + 1) = db • b t := by
    intro t
    rw [hb, mul_smul, mul_smul, hBi, hA, hB]
    simp only [db, map_mul, mul_smul]
  have hpa' : ∀ t, (eP ∘ P.model.halfPlaneCover) (a t) = periodicLoop (aChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (a t)) = _
    rw [hpa]
    exact eP.apply_symm_apply _
  have hpb' : ∀ t, (eP ∘ P.model.halfPlaneCover) (b t) = periodicLoop (bChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (b t)) = _
    rw [hpb]
    exact eP.apply_symm_apply _
  refine ⟨equivariant_lift_injective _ _ _ da hpa' hda (aChord_periodic_simple i)
      (fun n hn => (hpowers n 0 (by simpa using hn)).1),
    equivariant_lift_injective _ _ _ db hpb' hdb (bChord_periodic_simple i)
      (fun n hn => (hpowers 0 n (by simpa using hn.symm)).2), ?_⟩
  intro s t hst
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := aChord_bChord_meet_integer i s t
    ((hpa' s).symm.trans ((congrArg (eP ∘ P.model.halfPlaneCover) hst).trans (hpb' t)))
  have hdeck : da ^ k = db ^ l := by
    apply IsCancelSMul.right_cancel _ _ (a 0)
    rw [equivariant_line_zpow da a hda, h0, equivariant_line_zpow db b hdb,
      zero_add, zero_add, ← hk, ← hl]
    exact hst
  obtain ⟨hk0, hl0⟩ := hpowers k l hdeck
  constructor
  · simpa only [hk0, Int.cast_zero] using hk
  · simpa only [hl0, Int.cast_zero] using hl

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
