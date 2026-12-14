module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHyperbolicSelfTeichmuller

/-! A positive sharp square forces an actual original displacement minimum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
open Surfaces LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
local notation "QCPointR" => @TeichSpace X _ R.toRiemannAtlas.toChartedSpace
local notation "ModularR" =>
  @SourceQCModular.ModularGroup X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold

/-- Equality in the actual double displacement locates a minimum in the full
original marked quotient; the positive displacement excludes a reflected line. -/
theorem isMinimizingPoint_of_displacement_square
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (γ : ModularR) (p : QCPointR) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    0 < displacement R γ p →
    QCBookMetric.bookDistance p (γ ^ 2 • p) =
      2 * QCBookMetric.bookDistance p (γ • p) → IsMinimizingPoint R γ p := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)
  dsimp only
  intro hpos hdouble
  change dist p (γ ^ 2 • p) = 2 * dist p (γ • p) at hdouble
  change 0 < dist p (γ • p) at hpos
  have hiso : Isometry (fun z : QCPointR => γ • z) :=
    SourceQCModular.bookMetric_isometry hg (R.hasSourceGenus hgenus) γ
  have hpne : p ≠ γ ^ 2 • p := by
    apply dist_pos.mp
    rw [hdouble]
    linarith
  obtain ⟨hline, hunique, hbetween⟩ := originalTeichmullerStraightLineGeometry_proved R hg hgenus
  obtain ⟨ℓ, hℓ, hstart, hend⟩ := hline p (γ ^ 2 • p) hpne
  have hstep : dist (γ • p) (γ ^ 2 • p) = dist p (γ • p) := by
    rw [pow_two, mul_smul, hiso.dist_eq]
  have hmid : γ • p ∈ range ℓ := by
    apply hbetween ℓ hℓ 0 (dist p (γ ^ 2 • p)) (γ • p)
    rw [hstart, hend, hstep, hdouble]
    ring
  have hpℓ : p ∈ range ℓ := ⟨0, hstart⟩
  have hlast : γ ^ 2 • p ∈ range ℓ := ⟨dist p (γ ^ 2 • p), hend⟩
  have hγℓ : Isometry (fun t : ℝ => γ • ℓ t) := hiso.comp hℓ
  have hranges : range (fun t : ℝ => γ • ℓ t) = range ℓ := by
    apply hunique _ ℓ hγℓ hℓ (γ • p) (γ ^ 2 • p)
    · apply dist_pos.mp
      rw [hstep]
      exact hpos
    · exact ⟨0, congrArg (fun z : QCPointR => γ • z) hstart⟩
    · obtain ⟨r, hr⟩ := hmid
      refine ⟨r, ?_⟩
      change γ • ℓ r = γ ^ 2 • p
      rw [hr, pow_two, mul_smul]
    · exact hmid
    · exact hlast
  have hinvariant : (fun z : QCPointR => γ • z) '' range ℓ = range ℓ := by
    simpa only [range_comp'] using hranges
  rcases invariantLine_reflection_or_orbit_minimum
      R hg hgenus γ p ℓ hℓ hpℓ hinvariant with ⟨c, hc⟩ | ⟨_, hp⟩
  · obtain ⟨r, hr⟩ := hpℓ
    have hsqfix : γ ^ 2 • p = p := by
      rw [← hr, pow_two, mul_smul, hc, hc]
      congr 1
      ring
    exact False.elim (hpne hsqfix.symm)
  · exact hp

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
