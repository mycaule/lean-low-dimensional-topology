/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderOrbit

/-! One fixed finite test family suffices to identify the entire projective remainder. -/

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


theorem projectiveSpectrumHomeomorph_image_fricke_remainder
    (a₀ : A₀) (φ : OrientedSurfaceAut R) :
    projectiveSpectrumHomeomorph φ.toHomeomorph '' K₀ a₀ = K₀ a₀ := by
  have hj := projectiveSpectrumHomeomorph_image_markedLengthSpectrum R hg hgenus a₀ φ
  change _ '' (closure (range (I₀ a₀)) \ range (I₀ a₀)) =
    closure (range (I₀ a₀)) \ range (I₀ a₀)
  rw [range_frickeProjectiveMarkedLengthSpectrum, Set.image_sdiff
    (projectiveSpectrumHomeomorph φ.toHomeomorph).injective, Homeomorph.image_closure, hj]

/-- If any relatively open piece of the remainder is known to lie in the
intersection boundary and meets it, invariance forces equality everywhere. -/
theorem fricke_remainder_eq_of_open_patch (a₀ : A₀) (U : Set (P₀))
    (ho : IsOpen U) (hm : (B₀ ∩ U).Nonempty) (hu : K₀ a₀ ∩ U ⊆ B₀) :
    K₀ a₀ = B₀ := by
  refine subset_antisymm ?_
    (originalThurstonBoundary_subset_fricke_remainder R hg hgenus hA hAlt hGeom a₀)
  intro w hw
  obtain ⟨b, hb, hbU⟩ := hm
  have hc := originalThurstonBoundary_subset_smoothSpectrumOrbitClosure R hg hgenus
    hA hAlt hGeom a₀ w hw hb
  obtain ⟨_, hU, φ, rfl⟩ := mem_closure_iff.mp hc U ho hbU
  have hK : projectiveSpectrumHomeomorph φ.toHomeomorph w ∈ K₀ a₀ := by
    rw [← projectiveSpectrumHomeomorph_image_fricke_remainder R hg hgenus hA hAlt a₀ φ]
    exact mem_image_of_mem _ hw
  have hh := hu ⟨hK, hU⟩
  rw [← projectiveSpectrumHomeomorph_image_originalThurstonBoundary R hg hgenus hGeom
    φ.toHomeomorph] at hh
  exact (projectiveSpectrumHomeomorph φ.toHomeomorph).injective.mem_set_image.mp hh

/-- Any prescribed finite family meets a single simple curve simultaneously.
No mutual disjointness is required of the test curves. -/
theorem exists_simple_intersecting_finite (a₀ : A₀) (F : Finset (A₀)) :
    ∃ b : A₀, ∀ a ∈ F, 0 < ι b a := by
  let f := intersectionSpectrum R hg hgenus hGeom a₀
  have hgrowth := positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hgenus
    hGeom f (subset_closure (mem_range_self a₀))
  obtain ⟨φ, hφ⟩ := exists_oriented_smooth_making_finite_positive R hg hgenus hGeom f
    (hasPositiveCrossingPartners_of_dehnGrowth R hg hgenus hGeom f hgrowth)
    (zeroIntersectionDehnClassesFixed R hg hgenus hGeom) hgrowth F
  let E := essentialSimpleFreeClassEquiv φ.toHomeomorph
  refine ⟨E.symm a₀, fun a ha => ?_⟩
  have he := geometricIntersectionNumber_homeomorph R R hg hgenus hgenus hGeom hGeom
    φ.toHomeomorph (E.symm a₀) a
  change ι (E (E.symm a₀)) (E a) = _ at he
  rw [E.apply_symm_apply] at he
  rw [← he]
  exact Nat.cast_pos (α := ℝ) |>.mp (hφ a ha)

/-- The single open patch where a fixed finite list is positive suffices.
In particular the pants need not depend on the point of the boundary. -/
theorem fricke_remainder_eq_of_one_finite_domain
    (a₀ : A₀) (F : Finset (A₀)) (hF : F.Nonempty)
    (h : ∀ f : V₀, π₀ f ∈ K₀ a₀ → (∀ a ∈ F, 0 < (f.val a : ℝ)) → π₀ f ∈ B₀) :
    K₀ a₀ = B₀ := by
  apply fricke_remainder_eq_of_open_patch R hg hgenus hA hAlt hGeom a₀
    (finiteSpectrumProjectiveDomain F id) (isOpen_finiteSpectrumProjectiveDomain F hF id)
  · obtain ⟨b, hb⟩ := exists_simple_intersecting_finite R hg hgenus hGeom a₀ F
    exact ⟨j₀ b, subset_closure (mem_range_self b), intersectionSpectrum R hg hgenus hGeom b,
      fun a ha => Nat.cast_pos.mpr (hb a ha), rfl⟩
  · rintro _ ⟨hk, f, hf, rfl⟩
    exact h f hk hf

end LowDimensionalTopology.Geometry.Teichmuller
