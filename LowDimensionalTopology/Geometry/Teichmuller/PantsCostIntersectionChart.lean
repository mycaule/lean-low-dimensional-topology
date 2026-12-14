/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostRemainder

/-! Identifying the chart from dense intersection data on one positive parameter domain. -/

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
variable {J : Type} [Fintype J]
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)

local notation "M₀" => nonzeroWeightedIntersectionSpectrumClosure R hg hgenus hGeom
local notation "W₁" => closure (range (fun p : W₀ × A₀ =>
  Subtype.val (weightedIntersectionSpectrum R hg hgenus hGeom p)))

namespace PantsSublinearEstimate

variable {a : J → EssentialSimpleFreeClass X}
    {H : ↥(nativeNonnegativeLengthImage R hg hgenus hA hAlt) ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))}
    (Q : PantsSublinearEstimate _ a H)

/-- Recognition on a dense set of **one** positive parameter domain
suffices for the global identification. No bijectivity hypothesis on the
costs or separate direction of approximation is needed. -/
theorem remainder_eq_of_dense_intersection [Nonempty J] (a₀ : A₀)
    (S : Set (P₁)) (hS : Dense S)
    (hd : ∀ x ∈ S, Q.spectrum (pantsVector x) ∈ W₁) : K₀ a₀ = B₀ := by
  classical
  have hall : ∀ x, Q.spectrum (pantsVector x) ∈ W₁ := by
    have hc : IsClosed ((fun x => Q.spectrum (pantsVector x)) ⁻¹' W₁) :=
      isClosed_closure.preimage (Q.continuous_spectrum.comp continuous_pantsVector)
    intro x
    exact closure_minimal (show S ⊆ _ from fun _ hx => hd _ hx) hc (hS x)
  apply fricke_remainder_eq_of_one_finite_domain R hg hgenus hA hAlt hGeom a₀
    (Finset.univ.image a) (Finset.univ_nonempty.image a)
  intro f hf hp
  obtain ⟨x, hx⟩ := Q.scaled_limit_mem_range R hg hgenus hA hAlt a₀ f hf
    (fun j => hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  apply (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff R hg hgenus hGeom f).mpr
  change Q.spectrum (pantsVector x) = f.val at hx
  rw [← hx]
  exact hall x

/-- Once the two subsets are identified, each estimate gives exactly the
required image, down to the nonprojective positive weights. -/
theorem range_eq_positive_intersection [Nonempty J] (a₀ : A₀) (he : K₀ a₀ = B₀) :
    range (fun x : P₁ => Q.spectrum (pantsVector x)) =
      {u : N₀ | u ∈ M₀ ∧ ∀ j, 0 < (u (a j) : ℝ)} := by
  rw [Q.range_eq_positive_remainder R hg hgenus hA hAlt a₀, he]
  ext u
  constructor
  · rintro ⟨⟨f, rfl, hf⟩, hp⟩
    exact ⟨⟨(projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
      R hg hgenus hGeom f).mp hf, f.property⟩, hp⟩
  · rintro ⟨⟨hf, hn⟩, hp⟩
    exact ⟨⟨⟨u, hn⟩, rfl, (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
      R hg hgenus hGeom _).mpr hf⟩, hp⟩

include Q in
/-- The chart carries the same two inequalities simultaneously over all
thicknesses, all points, and all original classes. -/
theorem intersection_chart [Nonempty J] (a₀ : A₀) (he : K₀ a₀ = B₀) :
    ∃ z : ↥D₀ ≃ₜ ↥{u : N₀ | u ∈ M₀ ∧ ∀ j, 0 < (u (a j) : ℝ)},
      (∀ x j, ((z x).val (a j) : ℝ) = (x.val (a j) : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ b : A₀, ∃ C : ℝ, ∀ x : D₀,
        (∀ j, ε < (x.val (a j) : ℝ)) → ((z x).val b : ℝ) ≤ (x.val b : ℝ) ∧
          (x.val b : ℝ) ≤ ((z x).val b : ℝ) + C := by
  let h := Q.native_isEmbedding R hg hgenus hA hAlt
  let e' := Q.range_eq_positive_intersection R hg hgenus hA hAlt hGeom a₀ he
  let z := H.trans (h.toHomeomorph.trans (Homeomorph.setCongr e'))
  have hlen (x : D₀) (j : J) : ((H x).1 j).val = (x.val (a j) : ℝ) := by
    rw [← Q.cuff, H.symm_apply_apply]
  refine ⟨z, fun x j => (Q.spectrum_cuff (H x) j).trans (hlen x j), ?_⟩
  intro ε hε b
  obtain ⟨C, hC⟩ := Q.bound ε hε b
  refine ⟨C, fun x hx => ?_⟩
  have h' := hC (H x) fun j => (hx j).trans_eq (hlen x j).symm
  rw [H.symm_apply_apply] at h'
  exact h'

end PantsSublinearEstimate

end LowDimensionalTopology.Geometry.Teichmuller
