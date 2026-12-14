/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.DiscreteFrickeRemainderDensity
public import LowDimensionalTopology.Geometry.Teichmuller.ClosedDecomposingSystemCardinalities
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecomposingSystemExistence

/-! Fixed indexed geodesic pants adapted to every sufficiently short class of a discrete ray. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
local notation "K₀" => (fun a₀ => C₀ a₀ \ range (I₀ a₀))


local notation "N₀" => NonnegativeSpectrum X
local notation "D₀" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "Y₀" => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


set_option quotPrecheck false in
local notation "T₁" => TeichmullerSpace.{0,0} R
local notation "ℓ" => markedLengthSpectrum R hg hgenus

/-- Enumerate a maximal extension of the given classes on the original
geodesic model, keeping all prescribed free classes. -/
theorem exists_indexed_pants_containing_disjoint (S : Set A₀)
    (hS : S.Pairwise (fun a b => ι a b = 0)) :
    ∃ L ∈ indexedReferencePants R hg hgenus, S ⊆ range (fun j => (L j).freeClass) := by
  classical
  let := R.t2Space
  obtain ⟨c,he,_,hC⟩ := exists_disjoint_simple_representatives R hg hgenus hGeom S hS
  obtain ⟨E,hCE,hE⟩ := hC.exists_decomposingSystem_superset
  obtain ⟨hfin,_,hcard,_⟩ := closedDecomposingSystemCardinalities_proved R hg hgenus M₁ E hE
  let : Fintype E := hfin.fintype
  let e : J₀ ≃ E := (Fintype.equivFinOfCardEq (show Fintype.card E = 3*g-3 by
    rw [Set.fintypeCard_eq_ncard,hcard])).symm
  have h (j : J₀) : ∃ d : EssentialSimpleCircle X, range d.val = (e j).val := by
    obtain ⟨q,hq,htr⟩ := hE.exists_geodesic (e j).property
    obtain ⟨d,hd,_⟩ := q.exists_essentialSimpleCircle_general hq
    exact ⟨d,hd.trans htr⟩
  choose L hL using h
  have hr : range (fun j => range (L j).val) = E := by
    ext C
    constructor
    · rintro ⟨j,rfl⟩
      change range (L j).val ∈ E
      rw [hL]
      exact (e j).property
    · intro hC'
      obtain ⟨j,hj⟩ := e.surjective ⟨C,hC'⟩
      exact ⟨j,(hL j).trans (congrArg Subtype.val hj)⟩
  refine ⟨L,⟨?_,hr.symm ▸ hE⟩,?_⟩
  · intro i j h'
    exact e.injective (Subtype.ext ((hL i).symm.trans (h'.trans (hL j))))
  · intro a ha
    have hc : range (c a).val ∈ range (fun j => range (L j).val) :=
      hr.symm ▸ hCE (mem_image_of_mem _ ha)
    obtain ⟨j,hj⟩ := hc
    exact ⟨j,((L j).freeClass_eq_of_range_eq (c a) hj).trans (he a)⟩

/-- One fixed marking, one fixed pants system and one positive constant
work for every non-cuff curve, uniformly at all large scales. -/
theorem discrete_remainder_adapted_pants (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀)
    (hd : WDiscretelyValued f.val) :
    ∃ L ∈ indexedReferencePants R hg hgenus,
      (∃ j, (f.val (L j).freeClass : ℝ) = 0) ∧
      ∃ (t : W₀ → T₁) (C : A₀ → ℝ) (δ : ℝ), 0 < δ ∧
        ∀ᶠ r : W₀ in atTop, (∀ b, r.val * (f.val b : ℝ) ≤ (ℓ (t r) b : ℝ) ∧
          (ℓ (t r) b : ℝ) ≤ r.val * (f.val b : ℝ) + C b) ∧
        ∀ b, b ∉ range (fun j => (L j).freeClass) → δ < (ℓ (t r) b : ℝ) := by
  let G := closedCurveIntersectionGeometry R hg hgenus
  let Z := isolatedZeroClasses R hg hgenus G f.val
  obtain ⟨L,hL,hZ⟩ := exists_indexed_pants_containing_disjoint R hg hgenus G Z
    (fun _ ha _ hb _ => ha.2 _ hb.1)
  obtain ⟨t,C,δ,hδ,h,_⟩ := discrete_remainder_uniform_pinching R hg hgenus hA hAlt G a₀ f hf hd
  obtain ⟨b,hb⟩ := discrete_remainder_isolatedZeroClasses_nonempty R hg hgenus hA hAlt G a₀ f hf hd
  obtain ⟨j,hj⟩ := hZ hb
  refine ⟨L,hL,⟨j,?_⟩,t,C,δ,hδ,?_⟩
  · change (L j).freeClass = b at hj
    rw [hj]
    exact hb.1
  · exact h.mono fun _ hr => ⟨hr.1,fun a ha => lt_of_not_ge fun hn => ha (hZ (hr.2 a hn))⟩

end LowDimensionalTopology.Geometry.Teichmuller
