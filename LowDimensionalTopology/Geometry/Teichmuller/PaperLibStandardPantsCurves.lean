/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the standard hyperbolic pants construction from Google DeepMind's
formal-papers, commit e40841e338ca701766205118b02a9f4339ceef94,
PaperLib/Topology/SurfaceMappingClass/HyperbolicPants.lean. The covering
homotopy argument is adapted from HyperbolicCover.lean at the same commit
to the distinct, newer HyperbolicRealization model. See THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicPants
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.DeckMappingClass
public import LowDimensionalTopology.Geometry.Surfaces.GeneralMulticurve
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsCover
public import Mathlib.Data.Set.Card

/-!
# The standard pants cuffs as actual essential circles

The exact standard cuff-axis intersection theorem produces embedded,
pairwise disjoint circle maps on the same closed quotient surface. Their
unoriented free classes are distinct, by lifting an actual circle homotopy.
This supplies geometric input for the original-surface representative
theorems; it asserts no intrinsic completion or full FN realization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
open TauCeti.UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup

variable {g : ℕ} (hg : 2 ≤ g)

private theorem standard_projection_smul (γ : hyperbolicSurfaceGroup hg) (z : ℍ) :
    hyperbolicSurfaceProj hg (γ • z) = hyperbolicSurfaceProj hg z :=
  Quotient.sound ⟨γ, rfl⟩

/-- A free homotopy of whole circle maps conjugates their actual full
deck transformations. No simple-curve or geometric hypothesis is required. -/
theorem paperLib_circle_homotopy_deck_conjugacy
    {f k : C(Circle, HyperbolicSurface hg)} {c d : C(ℝ, ℍ)}
    {A B : hyperbolicSurfaceGroup hg}
    (hc : ∀ t : ℝ, hyperbolicSurfaceProj hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hd : ∀ t : ℝ, hyperbolicSurfaceProj hg (d t) = k (Circle.exp (2 * Real.pi * t)))
    (hcper : ∀ t : ℝ, c (t + 1) = A • c t)
    (hdper : ∀ t : ℝ, d (t + 1) = B • d t)
    (h : f.Homotopic k) :
    ∃ δ : hyperbolicSurfaceGroup hg, A * δ = δ * B :=
  circle_homotopy_deck_conjugacy (hyperbolicSurfaceProj hg)
    (hyperbolicSurfaceProj_isQuotientCoveringMap hg).isCoveringMap
    (standard_projection_smul hg) (fun _ _ h => Quotient.eq''.mp h)
    hc hd hcper hdper h

/-- The actual lifted cuff traversal, with one full standard deck period. -/
def paperLibStandardCuffLift (j : Fin (3 * g - 3)) : C(ℝ, ℍ) :=
  ⟨fun t => geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis
      (standardCuff_isHyperbolic hg j))
      (t * translationLength (standardCuff_isHyperbolic hg j)),
    (isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)⟩

theorem paperLibStandardCuffLift_add_one (j : Fin (3 * g - 3)) (t : ℝ) :
    paperLibStandardCuffLift hg j (t + 1) =
      standardCuff hg j • paperLibStandardCuffLift hg j t := by
  change geodesicLine _ ((t + 1) * _) =
    (standardCuff hg j : PSL(2, ℝ)) • geodesicLine _ (t * _)
  rw [add_mul, one_mul, smul_geodesicLine_hyperbolicAxis]

/-- The projection of the full standard traversal has period one. -/
theorem paperLibStandardCuff_periodic (j : Fin (3 * g - 3)) :
    Function.Periodic (hyperbolicSurfaceProj hg ∘ paperLibStandardCuffLift hg j) 1 := by
  intro t
  change hyperbolicSurfaceProj hg (paperLibStandardCuffLift hg j (t + 1)) = _
  rw [paperLibStandardCuffLift_add_one, standard_projection_smul]
  rfl

/-- The once-around standard cuff on the actual closed orbit surface. -/
def paperLibStandardCuffMap (j : Fin (3 * g - 3)) : C(Circle, HyperbolicSurface hg) := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous ((paperLibStandardCuff_periodic hg j).lift :
      AddCircle (1 : ℝ) → HyperbolicSurface hg) :=
    continuous_coinduced_dom.2
      ((hyperbolicSurfaceProj_isQuotientCoveringMap hg).continuous.comp
        (paperLibStandardCuffLift hg j).continuous)
  exact ⟨fun z => (paperLibStandardCuff_periodic hg j).lift (e.symm z),
    hcont.comp e.symm.continuous⟩

theorem paperLibStandardCuffMap_exp (j : Fin (3 * g - 3)) (t : ℝ) :
    paperLibStandardCuffMap hg j (Circle.exp (2 * Real.pi * t)) =
      hyperbolicSurfaceProj hg (paperLibStandardCuffLift hg j t) := by
  have he : (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm
      (Circle.exp (2 * Real.pi * t)) = (t : AddCircle (1 : ℝ)) := by
    apply (AddCircle.homeomorphCircle (T := 1) one_ne_zero).injective
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk]
    simp only [div_one]
  change (paperLibStandardCuff_periodic hg j).lift
    ((AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * t))) = _
  rw [he]
  rfl

private theorem standard_cuff_zpow (j : Fin (3 * g - 3)) (n : ℤ) (t : ℝ) :
    (standardCuff hg j ^ n) • paperLibStandardCuffLift hg j t =
      paperLibStandardCuffLift hg j (t + (n : ℝ)) := by
  have hstep (s : ℝ) : standardCuff hg j • paperLibStandardCuffLift hg j s =
      paperLibStandardCuffLift hg j (s + 1) := (paperLibStandardCuffLift_add_one hg j s).symm
  have hinv (s : ℝ) : (standardCuff hg j)⁻¹ • paperLibStandardCuffLift hg j s =
      paperLibStandardCuffLift hg j (s - 1) := by
    rw [inv_smul_eq_iff, hstep, sub_add_cancel]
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

private theorem standard_cuff_lift_injective (j : Fin (3 * g - 3)) :
    Function.Injective (paperLibStandardCuffLift hg j) := by
  intro s t hst
  exact mul_right_cancel₀ (translationLength_pos (standardCuff_isHyperbolic hg j)).ne'
    (geodesicLine_injective _ hst)

/-- The exact cyclic-coset criterion proves single traversal of every cuff. -/
theorem paperLibStandardCuffMap_injective (j : Fin (3 * g - 3)) :
    Function.Injective (paperLibStandardCuffMap hg j) := by
  intro u v huv
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e.symm u)
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm v)
  have hu : u = e (s : AddCircle (1 : ℝ)) := (congrArg e hs).trans (e.apply_symm_apply u) |>.symm
  have hv : v = e (t : AddCircle (1 : ℝ)) := (congrArg e ht).trans (e.apply_symm_apply v) |>.symm
  have hst : hyperbolicSurfaceProj hg (paperLibStandardCuffLift hg j s) =
      hyperbolicSurfaceProj hg (paperLibStandardCuffLift hg j t) := by
    simpa only [hu, hv, paperLibStandardCuffMap, e, Homeomorph.symm_apply_apply,
      ContinuousMap.coe_mk, Function.Periodic.lift_coe, Function.comp_apply] using huv
  obtain ⟨δ, hδ⟩ := Quotient.eq''.mp hst
  have hinter : (range (geodesicLine ((1 : PSL(2, ℝ)) *
        TauCeti.UpperHalfPlane.hyperbolicAxis (standardCuff_isHyperbolic hg j))) ∩
      range (geodesicLine ((δ : PSL(2, ℝ)) *
        TauCeti.UpperHalfPlane.hyperbolicAxis (standardCuff_isHyperbolic hg j)))).Nonempty := by
    refine ⟨paperLibStandardCuffLift hg j s, ?_, ?_⟩
    · exact ⟨s * translationLength (standardCuff_isHyperbolic hg j), by simp [paperLibStandardCuffLift]⟩
    · exact ⟨t * translationLength (standardCuff_isHyperbolic hg j), by
        simpa only [← smul_geodesicLine, Subgroup.smul_def, paperLibStandardCuffLift,
          ContinuousMap.coe_mk] using hδ⟩
  have hδpow := ((standardCuff_axis_inter_iff hg j j 1 δ).mp hinter).2
  simp only [inv_one, one_mul] at hδpow
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hδpow
  have hts : t + (n : ℝ) = s := standard_cuff_lift_injective hg j (by
    rw [← standard_cuff_zpow, hn]
    exact hδ)
  have hnzero : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
  rw [hu, hv, ← hts, AddCircle.coe_add, hnzero, add_zero]

/-- Each standard cuff is essential on this same closed quotient. -/
theorem paperLibStandardCuffMap_not_nullhomotopic (j : Fin (3 * g - 3)) :
    ¬ (paperLibStandardCuffMap hg j).Nullhomotopic := by
  rintro ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨δ, hδ⟩ := paperLib_circle_homotopy_deck_conjugacy hg
    (c := paperLibStandardCuffLift hg j) (d := ContinuousMap.const ℝ z)
    (A := standardCuff hg j) (B := 1)
    (fun t => (paperLibStandardCuffMap_exp hg j t).symm) (fun _ => rfl)
    (paperLibStandardCuffLift_add_one hg j) (fun _ => by simp) hx
  apply standardCuff_ne_one hg j
  have hc := congrArg (fun a : hyperbolicSurfaceGroup hg => a * δ⁻¹) hδ
  simpa [mul_assoc] using hc

/-- The standard cuffs, expressed in the project's original essential-circle
predicate rather than as unparametrized axes or group elements. -/
def paperLibStandardPantsCircle (j : Fin (3 * g - 3)) :
    EssentialSimpleCircle (HyperbolicSurface hg) :=
  ⟨paperLibStandardCuffMap hg j, paperLibStandardCuffMap_injective hg j,
    paperLibStandardCuffMap_not_nullhomotopic hg j⟩

/-- The geometric image is exactly the projection of the full standard axis. -/
theorem paperLibStandardPantsCircle_range (j : Fin (3 * g - 3)) :
    range (paperLibStandardPantsCircle hg j).val = hyperbolicSurfaceProj hg ''
      range (geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis
        (standardCuff_isHyperbolic hg j))) := by
  change range (paperLibStandardCuffMap hg j) = _
  have hL : translationLength (standardCuff_isHyperbolic hg j) ≠ 0 :=
    (translationLength_pos (standardCuff_isHyperbolic hg j)).ne'
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hθ : θ = 2 * Real.pi * (θ / (2 * Real.pi)) := by field_simp [h2pi]
    rw [hθ, paperLibStandardCuffMap_exp]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨Circle.exp (2 * Real.pi * (s / translationLength (standardCuff_isHyperbolic hg j))), ?_⟩
    rw [paperLibStandardCuffMap_exp]
    change hyperbolicSurfaceProj hg (geodesicLine _ ((s / _) * _)) = _
    rw [div_mul_cancel₀ s hL]

/-- Distinct canonical cuffs are geometrically disjoint on the actual
quotient, including after arbitrary deck translation of either axis. -/
theorem paperLibStandardPantsCircle_disjoint
    (i j : Fin (3 * g - 3)) (hij : i ≠ j) :
    Disjoint (range (paperLibStandardPantsCircle hg i).val)
      (range (paperLibStandardPantsCircle hg j).val) := by
  rw [paperLibStandardPantsCircle_range, paperLibStandardPantsCircle_range]
  apply Set.disjoint_left.mpr
  rintro x ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, heq⟩
  obtain ⟨δ, hδ⟩ := Quotient.eq''.mp heq.symm
  apply hij
  apply ((standardCuff_axis_inter_iff hg i j 1 δ).mp ?_).1
  refine ⟨geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis
      (standardCuff_isHyperbolic hg i)) s, ?_, ?_⟩
  · exact ⟨s, by simp⟩
  · exact ⟨t, by simpa only [← smul_geodesicLine, Subgroup.smul_def] using hδ⟩

private theorem standard_cuff_index_eq_of_axis_eq
    (i j : Fin (3 * g - 3)) (δ : hyperbolicSurfaceGroup hg)
    (haxis : range (geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis
        (standardCuff_isHyperbolic hg i))) = (δ : PSL(2, ℝ)) •
      range (geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis
        (standardCuff_isHyperbolic hg j)))) : i = j := by
  have hz := (Set.ext_iff.mp haxis
    (geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis (standardCuff_isHyperbolic hg i)) 0)).mp
    (mem_range_self 0)
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hz
  apply ((standardCuff_axis_inter_iff hg i j 1 δ).mp ?_).1
  refine ⟨geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis
    (standardCuff_isHyperbolic hg i)) 0, ⟨0, by simp⟩, t, ?_⟩
  simpa only [← smul_geodesicLine] using ht

private theorem standard_cuff_index_eq_of_conjugacy
    (i j : Fin (3 * g - 3)) (δ : hyperbolicSurfaceGroup hg)
    (h : standardCuff hg i * δ = δ * standardCuff hg j ∨
      standardCuff hg i * δ = δ * (standardCuff hg j)⁻¹) : i = j := by
  apply standard_cuff_index_eq_of_axis_eq hg i j δ
  rcases h with h | h
  · have hc : (standardCuff hg i : PSL(2, ℝ)) =
        (δ : PSL(2, ℝ)) * (standardCuff hg j : PSL(2, ℝ)) * (δ : PSL(2, ℝ))⁻¹ := by
      have hp := congrArg Subtype.val h
      simp only [Subgroup.coe_mul] at hp
      calc
        (standardCuff hg i : PSL(2, ℝ)) =
            ((standardCuff hg i : PSL(2, ℝ)) * δ) * (δ : PSL(2, ℝ))⁻¹ := by group
        _ = _ := by rw [hp]
    simpa only [← hc] using range_geodesicLine_hyperbolicAxis_conj
      (δ : PSL(2, ℝ)) (standardCuff_isHyperbolic hg j)
  · have hc : (standardCuff hg i : PSL(2, ℝ)) =
        (δ : PSL(2, ℝ)) * (standardCuff hg j : PSL(2, ℝ))⁻¹ * (δ : PSL(2, ℝ))⁻¹ := by
      have hp := congrArg Subtype.val h
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hp
      calc
        (standardCuff hg i : PSL(2, ℝ)) =
            ((standardCuff hg i : PSL(2, ℝ)) * δ) * (δ : PSL(2, ℝ))⁻¹ := by group
        _ = _ := by rw [hp]
    have hax := range_geodesicLine_hyperbolicAxis_conj (δ : PSL(2, ℝ))
      (isHyperbolic_inv_iff.2 (standardCuff_isHyperbolic hg j))
    rw [range_geodesicLine_hyperbolicAxis_inv] at hax
    simpa only [← hc] using hax

/-- The canonical cuffs have distinct full unoriented free homotopy
classes. Disjointness alone would not imply this conclusion. -/
theorem paperLibStandardPantsCircle_freeClass_injective :
    Function.Injective (fun j : Fin (3 * g - 3) => (paperLibStandardPantsCircle hg j).freeClass) := by
  intro i j hij
  rcases ((paperLibStandardPantsCircle hg i).freeClass_eq_iff
    (paperLibStandardPantsCircle hg j)).mp hij with h | h
  · obtain ⟨δ, hδ⟩ := paperLib_circle_homotopy_deck_conjugacy hg
      (c := paperLibStandardCuffLift hg i) (d := paperLibStandardCuffLift hg j)
      (fun t => (paperLibStandardCuffMap_exp hg i t).symm)
      (fun t => (paperLibStandardCuffMap_exp hg j t).symm)
      (paperLibStandardCuffLift_add_one hg i) (paperLibStandardCuffLift_add_one hg j) h
    exact standard_cuff_index_eq_of_conjugacy hg i j δ (Or.inl hδ)
  · let d : C(ℝ, ℍ) := ⟨fun t => paperLibStandardCuffLift hg j (-t),
      (paperLibStandardCuffLift hg j).continuous.comp continuous_neg⟩
    have hd (t : ℝ) : hyperbolicSurfaceProj hg (d t) =
        ((paperLibStandardPantsCircle hg j).val.comp circleReversal)
          (Circle.exp (2 * Real.pi * t)) := by
      change hyperbolicSurfaceProj hg (paperLibStandardCuffLift hg j (-t)) =
        paperLibStandardCuffMap hg j ((Circle.exp (2 * Real.pi * t))⁻¹)
      rw [← Circle.exp_neg, show -(2 * Real.pi * t) = 2 * Real.pi * (-t) by ring]
      exact (paperLibStandardCuffMap_exp hg j (-t)).symm
    have hdper (t : ℝ) : d (t + 1) = (standardCuff hg j)⁻¹ • d t := by
      change paperLibStandardCuffLift hg j (-(t + 1)) =
        (standardCuff hg j)⁻¹ • paperLibStandardCuffLift hg j (-t)
      rw [eq_inv_smul_iff]
      have hp := paperLibStandardCuffLift_add_one hg j (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at hp
      exact hp.symm
    obtain ⟨δ, hδ⟩ := paperLib_circle_homotopy_deck_conjugacy hg
      (c := paperLibStandardCuffLift hg i) (d := d)
      (fun t => (paperLibStandardCuffMap_exp hg i t).symm) hd
      (paperLibStandardCuffLift_add_one hg i) hdper h
    exact standard_cuff_index_eq_of_conjugacy hg i j δ (Or.inr hδ)

/-- The complete canonical finite cuff family satisfies the original
multicurve predicate, with geometric and free-class distinctness proved. -/
theorem paperLibStandardPantsCircle_isMulticurve :
    IsMulticurve (range (paperLibStandardPantsCircle hg)) := by
  constructor
  · rintro c ⟨i, rfl⟩ d ⟨j, rfl⟩ hne
    exact paperLibStandardPantsCircle_disjoint hg i j
      (fun h => hne (congrArg (paperLibStandardPantsCircle hg) h))
  · rintro c ⟨i, rfl⟩ d ⟨j, rfl⟩ hclass
    exact congrArg (paperLibStandardPantsCircle hg)
      (paperLibStandardPantsCircle_freeClass_injective hg hclass)

/-- The actual circle representatives themselves are distinct. -/
theorem paperLibStandardPantsCircle_injective :
    Function.Injective (paperLibStandardPantsCircle hg) := by
  intro i j hij
  exact paperLibStandardPantsCircle_freeClass_injective hg
    (congrArg EssentialSimpleCircle.freeClass hij)

/-- There are exactly `3g - 3` actual distinct canonical cuff circles. -/
theorem paperLibStandardPantsCircle_ncard :
    (range (paperLibStandardPantsCircle hg)).ncard = 3 * g - 3 := by
  simpa using Set.ncard_range_of_injective (paperLibStandardPantsCircle_injective hg)

/-- The standard cuff system inhabits the original finite nonempty
admissible-multicurve record used by simultaneous straightening. -/
def paperLibStandardPantsMulticurve : AdmissibleMulticurve (HyperbolicSurface hg) := by
  classical
  have hmem (c : EssentialSimpleCircle (HyperbolicSurface hg)) :
      c ∈ Finset.univ.image (paperLibStandardPantsCircle hg) ↔
        c ∈ range (paperLibStandardPantsCircle hg) := by simp
  refine
    { curves := Finset.univ.image (paperLibStandardPantsCircle hg)
      nonempty := ?_
      disjoint := ?_
      classes_injective := ?_ }
  · exact ⟨paperLibStandardPantsCircle hg ⟨0, by omega⟩, by simp⟩
  · intro c hc d hd hne
    exact (paperLibStandardPantsCircle_isMulticurve hg).1 ((hmem c).mp hc) ((hmem d).mp hd) hne
  · intro c hc d hd hclass
    exact (paperLibStandardPantsCircle_isMulticurve hg).2 ((hmem c).mp hc) ((hmem d).mp hd) hclass

/-- The admissible-family record retains the exact number of cuffs. -/
theorem paperLibStandardPantsMulticurve_card :
    (paperLibStandardPantsMulticurve hg).curves.card = 3 * g - 3 := by
  classical
  change (Finset.univ.image (paperLibStandardPantsCircle hg)).card = _
  rw [Finset.card_image_of_injective _ (paperLibStandardPantsCircle_injective hg), Finset.card_univ]
  exact Fintype.card_fin _

end LowDimensionalTopology.Geometry.Teichmuller
