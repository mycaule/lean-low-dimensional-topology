/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local standard pants tiles and simultaneous straightening
of The PaperLib contributors, google-deepmind/formal-papers commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsComponents
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsOriginal
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerMulticurveStraightening
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDecompositionTransport

/-! A complete actual component census for the original standard geodesic
cut, without a pre-existing FN reference realization. Simultaneous ambient
straightening matches all actual original geodesic cuffs with their standard
circle traces, and the same homeomorphism transports every actual component.
Pants-type recognition and the intrinsic cuff-copy incidence are separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC
open TauCeti.UpperHalfPlane

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 2 ≤ g) {M : HyperbolicSurfaceModel R.toRiemannSurface}

/-- The cuff-matching homeomorphism transports the literal entire standard
cuff family onto exactly the specified original geodesic family. -/
theorem paperLibStandardCuffFamily_image_eq
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (f : HyperbolicSurface hg ≃ₜ X)
    (himage : ∀ j, f '' range (paperLibStandardPantsCircle hg j).val = range (q j).curve) :
    (fun V : Set (HyperbolicSurface hg) => f '' V) ''
      range (fun j => range (paperLibStandardPantsCircle hg j).val) =
        range (fun j => range (q j).curve) := by
  calc
    _ = range (fun j => f '' range (paperLibStandardPantsCircle hg j).val) :=
      (range_comp (fun V : Set (HyperbolicSurface hg) => f '' V)
        (fun j => range (paperLibStandardPantsCircle hg j).val)).symm
    _ = range (fun j => range (q j).curve) := congrArg range (funext himage)

/-- The exact `2g - 2` standard labels enumerate ALL actual components of
the original geodesic cut under the specified actual cuff-matching map. -/
def paperLibOriginalStandardPantsComponentEquivOfCuffImages
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (f : HyperbolicSurface hg ≃ₜ X)
    (himage : ∀ j, f '' range (paperLibStandardPantsCircle hg j).val = range (q j).curve) :
    Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (q j).curve))} :=
  ((paperLibStandardPantsComponentEquiv hg).trans
    (geodesicComplementComponents.imageEquiv f _)).trans
      (Set.equivOfEq (congrArg geodesicComplementComponents
        (paperLibStandardCuffFamily_image_eq hg q f himage)))

/-- Each original same-label component is literally the image of its
specified standard pants-tile component. -/
theorem paperLibOriginalStandardPantsComponentEquivOfCuffImages_val
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (f : HyperbolicSurface hg ≃ₜ X)
    (himage : ∀ j, f '' range (paperLibStandardPantsCircle hg j).val = range (q j).curve)
    (a : Fin (2 * g - 2)) :
    (paperLibOriginalStandardPantsComponentEquivOfCuffImages hg q f himage a).val =
      f '' (paperLibStandardPantsComponentEquiv hg a).val := rfl

/-- Without a reference FN realization, produce the actual `3g - 3`
standard original geodesic cuffs, a whole cuff-matching homeomorphism and
the complete literal `2g - 2` complement-component enumeration. -/
theorem exists_original_standard_pants_cuff_component_straightening
    (hgenus : R.HasGenus g) (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ (q : Fin (3 * g - 3) → OriginalClosedGeodesic M)
      (f : HyperbolicSurface hg ≃ₜ X)
      (component : Fin (2 * g - 2) ≃
        {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (q j).curve))}),
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsSimpleGeodesicFamily M (range (fun j => range (q j).curve)) ∧
      (∀ j, f '' range (paperLibStandardPantsCircle hg j).val = range (q j).curve) ∧
      (∀ a, (component a).val = f '' (paperLibStandardPantsComponentEquiv hg a).val) ∧
      (geodesicComplementComponents (range (fun j => range (q j).curve))).ncard = 2 * g - 2 ∧
      ∀ j, FreelyHomotopic
        (circleRepresentativeLoop (paperLibOriginalStandardPantsCircle R hg hgenus j).val)
        (q j).toLoop := by
  classical
  let := R.t2Space
  let := R.compactSpace
  obtain ⟨q, hsimple, hdistinct, hfamily, _hfinite, _hcard, hfree⟩ :=
    exists_original_standard_pants_cuffs R hg hgenus M
  have hd (j : Fin (3 * g - 3)) := (q j).exists_essentialSimpleCircle (hsimple j)
  choose d hdtrace hdfree using hd
  have hddis : Pairwise fun i j => Disjoint (range (d i).val) (range (d j).val) := by
    intro i j hij
    rw [hdtrace, hdtrace]
    exact hfamily.2 (mem_range_self i) (mem_range_self j) (fun he => hij (hdistinct he))
  have hclasses (j : Fin (3 * g - 3)) :
      (paperLibOriginalStandardPantsCircle R hg hgenus j).freeClass = (d j).freeClass := by
    apply (EssentialSimpleCircle.freeClass_eq_iff _ _).mpr
    left
    apply (circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
    exact s30b_fh_trans (hfree j) (s30b_fh_symm (hdfree j))
  let e := originalHomeomorphPaperLibGeodesicSurface R hg hgenus
  obtain ⟨Φ, hΦ⟩ := PaperLibBaer.exists_ambientIsotopy_matching_finite_family hg e
    (3 * g - 3) (paperLibOriginalStandardPantsCircle R hg hgenus) d
    (paperLibOriginalStandardPantsCircle_disjoint R hg hgenus) hddis
    (paperLibOriginalStandardPantsCircle_freeClass_injective R hg hgenus) hclasses
  let E := originalHomeomorphPaperLibHyperbolicSurface R hg hgenus
  let f := E.symm.trans Φ.finalHomeomorph
  have himage (j : Fin (3 * g - 3)) :
      f '' range (paperLibStandardPantsCircle hg j).val = range (q j).curve := by
    change (Φ.finalHomeomorph ∘ E.symm) '' range (paperLibStandardPantsCircle hg j).val = _
    rw [image_comp]
    have hc : E.symm '' range (paperLibStandardPantsCircle hg j).val =
        range (paperLibOriginalStandardPantsCircle R hg hgenus j).val := by
      change E.symm '' range (paperLibStandardPantsCircle hg j).val =
        range (E.symm ∘ (paperLibStandardPantsCircle hg j).val)
      exact (range_comp _ _).symm
    rw [hc, hΦ, hdtrace]
  let component := paperLibOriginalStandardPantsComponentEquivOfCuffImages hg q f himage
  have hcount : (geodesicComplementComponents (range (fun j => range (q j).curve))).ncard =
      2 * g - 2 := by
    rw [← Nat.card_coe_set_eq]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Nat.card_congr component.symm
  exact ⟨q, f, component, hsimple, hdistinct, hfamily, himage, fun _ => rfl, hcount, hfree⟩

end LowDimensionalTopology.Geometry.Teichmuller
