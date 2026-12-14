/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothSpectrumOrbit
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderDehnEstimate

/-! Every added ray accumulates under smooth markings on every simple intersection ray. -/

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

/-- Large powers of one twist converge to the corresponding intersection
ray on the whole open domain where the core coordinate is positive. -/
theorem exists_smooth_twist_tendsto_intersection (a₀ : A₀) (a : A₀) :
    ∃ φ : ℕ → OrientedSurfaceAut R, ∀ f : V₀, π₀ f ∈ K₀ a₀ → 0 < (f.val a : ℝ) →
      Tendsto (fun k => projectiveSpectrumHomeomorph (φ k).toHomeomorph (π₀ f))
        atTop (𝓝 (j₀ a)) := by
  obtain ⟨c, rfl, A, hA', ho, t, ht, hcore, φ, hφ⟩ :=
    exists_smooth_twist_powers R hg hgenus a
  refine ⟨φ, fun f hf hc => tendsto_projectiveSpectrumHomeomorph_of_bounded_error
    R hg hgenus hGeom c.freeClass f hc (fun k => (φ k).toHomeomorph) ?_⟩
  intro b
  refine ⟨(f.val b : ℝ) + 2 * (ι c.freeClass b : ℝ) * (f.val c.freeClass : ℝ), fun k _ => ?_⟩
  rw [← hφ k, ← mul_assoc]
  exact (fricke_remainder_dehn_pow_error R hg hgenus hA hAlt hGeom a₀ f hf
    c A hA' ho t ht hcore b k).2

/-- Once a closed invariant set meets the remainder, it contains the
entire original intersection boundary. This does not identify the two sets. -/
theorem originalThurstonBoundary_subset_of_invariant_meeting_remainder
    (a₀ : A₀) (S : Set (P₀)) (hS : IsClosed S)
    (hi : ∀ φ : OrientedSurfaceAut R, MapsTo (projectiveSpectrumHomeomorph φ.toHomeomorph) S S)
    (hm : (S ∩ K₀ a₀).Nonempty) : B₀ ⊆ S := by
  have hhit (a : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀) (hfs : π₀ f ∈ S)
      (ha : 0 < (f.val a : ℝ)) : j₀ a ∈ S := by
    obtain ⟨φ, h⟩ := exists_smooth_twist_tendsto_intersection R hg hgenus hA hAlt hGeom a₀ a
    exact hS.mem_of_tendsto (h f hf ha) (Eventually.of_forall fun k => hi (φ k) hfs)
  apply closure_minimal _ hS
  rintro _ ⟨a, rfl⟩
  refine simple_class_crossing_induction R hg hgenus hGeom
    (R.hyperbolicOfGenusGeTwo hg hgenus).model (fun b => j₀ b ∈ S) ?_ ?_ a
  · obtain ⟨w, hws, hw⟩ := hm
    obtain ⟨f, rfl⟩ := Quotient.exists_rep w
    obtain ⟨c, hc⟩ : ∃ c, 0 < (f.val c : ℝ) := by
      by_contra! h
      exact f.property (funext fun c => NNReal.eq (le_antisymm (h c) (f.val c).property))
    exact ⟨c, hhit c f hw hws hc⟩
  · intro b c hb hbc
    apply hhit c (intersectionSpectrum R hg hgenus hGeom b) _ hb
    · exact Nat.cast_pos.mpr hbc
    · exact originalThurstonBoundary_subset_fricke_remainder R hg hgenus hA hAlt hGeom a₀
        (subset_closure (mem_range_self b))

theorem originalThurstonBoundary_subset_smoothSpectrumOrbitClosure
    (a₀ : A₀) (w : P₀) (hw : w ∈ K₀ a₀) :
    B₀ ⊆ closure (smoothSpectrumOrbit R w) :=
  originalThurstonBoundary_subset_of_invariant_meeting_remainder R hg hgenus hA hAlt hGeom
    a₀ _ isClosed_closure (smoothSpectrumOrbitClosure_invariant R w)
      ⟨w, subset_closure (self_mem_smoothSpectrumOrbit R w), hw⟩

include hAlt in
/-- Every smooth positive orbit in the intersection boundary is dense in it. -/
theorem smoothSpectrumOrbitClosure_eq_originalThurstonBoundary
    (w : P₀) (hw : w ∈ B₀) : closure (smoothSpectrumOrbit R w) = B₀ := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep w
  obtain ⟨a, _⟩ : ∃ a, f.val a ≠ 0 := Function.ne_iff.mp f.property
  exact subset_antisymm
    (smoothSpectrumOrbitClosure_subset_originalThurstonBoundary R hg hgenus hGeom hw)
    (originalThurstonBoundary_subset_smoothSpectrumOrbitClosure R hg hgenus hA hAlt hGeom a _
      (originalThurstonBoundary_subset_fricke_remainder R hg hgenus hA hAlt hGeom a hw))

end LowDimensionalTopology.Geometry.Teichmuller
