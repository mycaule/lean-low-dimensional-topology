/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedLengthsOfBoundaryDegrees
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRelativeSeamCoordinates

/-! The actual ambient cuff maps and the maps of closed-core traces induce
the same circle clocks. The chosen clocks use the full labelled comparison,
including the case of two different labels of a single piece. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

section Clock

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (U : Set X) (q : OriginalClosedGeodesic M)
    (ht : range q.curve ⊆ closure U) (C : closure U ≃ₜ pantsClosedPlanarRegion)
    (i : Fin 3)

/-- The entire labelled comparison determines a homeomorphism from the
standard clock onto the actual full trace in the closed core. -/
theorem exists_original_pants_core_clock
    (hl : ∀ z : closure U, z.val ∈ range q.curve ↔ (C z).val ∈ pantsModelBoundaryCircle i) :
    ∃ κ : Circle ≃ₜ range (originalPantsCuffParameter U q ht),
      ∀ v, C (κ v).val = pantsBoundaryClock i v := by
  have hc (z : closure U) : z ∈ range (originalPantsCuffParameter U q ht) ↔
      (C z).val ∈ pantsModelBoundaryCircle i := by
    rw [← hl]
    constructor
    · rintro ⟨t, rfl⟩
      exact original_cuff_period_mem_trace q t
    · rintro ⟨t, he⟩
      exact ⟨(t : AddCircle (1 : ℝ)), Subtype.ext he⟩
  let K : range (originalPantsCuffParameter U q ht) ≃ₜ pantsBoundaryTrace i := C.subtype hc
  exact ⟨(pantsBoundaryClockHomeomorph i).trans K.symm, fun v =>
    congrArg Subtype.val (K.apply_symm_apply (pantsBoundaryClockHomeomorph i v))⟩

/-- The clock in the ambient surface is evaluated on exactly the same
points as its closed-core version. -/
theorem original_pants_ambient_clock
    (κ : Circle ≃ₜ range (originalPantsCuffParameter U q ht))
    (hκ : ∀ v, C (κ v).val = pantsBoundaryClock i v)
    (Φ : OpenPartialHomeomorph X ℂ) (hs : closure U ⊆ Φ.source)
    (hΦ : ∀ z : closure U, Φ z.val = (C z).val) (v : Circle) :
    let k := κ.trans (originalPantsCuffTraceHomeomorph U q ht)
    (k v).val ∈ Φ.source ∧ Φ (k v).val = (pantsBoundaryClock i v).val := by
  exact ⟨hs (κ v).val.property, (hΦ (κ v).val).trans (congrArg Subtype.val (hκ v))⟩

end Clock

/-- Express a boundary identification in either the core or ambient
coordinates without changing the induced homeomorphism of the circle. -/
theorem paired_clock_change_carrier
    {B₀ B₁ A₀ A₁ : Type} [TopologicalSpace B₀] [TopologicalSpace B₁]
    [TopologicalSpace A₀] [TopologicalSpace A₁]
    (κ₀ : Circle ≃ₜ B₀) (κ₁ : Circle ≃ₜ B₁)
    (e₀ : B₀ ≃ₜ A₀) (e₁ : B₁ ≃ₜ A₁) (H : A₀ ≃ₜ A₁) :
    κ₀.trans ((e₀.trans (H.trans e₁.symm)).trans κ₁.symm) =
      (κ₀.trans e₀).trans (H.trans (κ₁.trans e₁).symm) := by
  ext v
  rfl

end LowDimensionalTopology.Geometry.Teichmuller
