/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsData

/-! # Compact original carriers have no whole proper funnel end

The half-annulus in the original funnel definition is noncompact: its norm
has values arbitrarily close to its excluded outer radius. A closed embedding
of the entire intrinsic completion into a compact original carrier would
make that half-annulus compact. The contradiction retains the whole-end
and closed-projection clauses of the original definition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller

/-- The retained half-annulus has no outer boundary circle and is not compact. -/
theorem not_compactSpace_hubbardHalfAnnulus (ρ : ℝ) (hρ : 1 < ρ) :
    ¬ CompactSpace (hubbardHalfAnnulus ρ) := by
  intro hc
  let := hc
  have hρpos : 0 < ρ := by linarith
  have hρsq : ρ < ρ ^ 2 := by nlinarith
  let z : hubbardHalfAnnulus ρ :=
    ⟨⟨(ρ : ℂ), by
      change 1 < ‖(ρ : ℂ)‖ ∧ ‖(ρ : ℂ)‖ < ρ ^ 2
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos] using ⟨hρ, hρsq⟩⟩,
      by
        change ρ ≤ ‖(ρ : ℂ)‖
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, le_refl]⟩
  let : Nonempty (hubbardHalfAnnulus ρ) := ⟨z⟩
  have hcont : Continuous (fun w : hubbardHalfAnnulus ρ => ‖w.val.val‖) := by fun_prop
  obtain ⟨p, _hp, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set (hubbardHalfAnnulus ρ)).Nonempty) hcont.continuousOn
  have hplower : ρ ≤ ‖p.val.val‖ := p.property
  have hpupper : ‖p.val.val‖ < ρ ^ 2 := p.val.property.2
  let r : ℝ := (‖p.val.val‖ + ρ ^ 2) / 2
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hrnorm : ‖(r : ℂ)‖ = r := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
  let q : hubbardHalfAnnulus ρ :=
    ⟨⟨(r : ℂ), by
      change 1 < ‖(r : ℂ)‖ ∧ ‖(r : ℂ)‖ < ρ ^ 2
      rw [hrnorm]
      dsimp [r]
      constructor <;> linarith⟩,
      by
        change ρ ≤ ‖(r : ℂ)‖
        rw [hrnorm]
        dsimp [r]
        linarith⟩
  have hle : ‖q.val.val‖ ≤ ‖p.val.val‖ := hmax (mem_univ q)
  change ‖(r : ℂ)‖ ≤ ‖p.val.val‖ at hle
  rw [hrnorm] at hle
  dsimp [r] at hle
  linarith

/-- Compactness of the same original carrier excludes the precise original
whole-funnel alternative, with no finite-type or genus hypothesis. -/
theorem OriginalCompleteGeodesicBoundaryMetric.hasNoFunnelEnds_of_compact
    {S : Type} [TopologicalSpace S] [CompactSpace S]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) : OriginalHasNoFunnelEnds G := by
  rintro ⟨c, _hc, _hgeo, x, _hx, W, hW, ρ, hρ, _Mρ, e, _hdist, _hint, _hboundary⟩
  let := hW.compactSpace
  exact not_compactSpace_hubbardHalfAnnulus ρ hρ e.compactSpace

end LowDimensionalTopology.Geometry.Surfaces
