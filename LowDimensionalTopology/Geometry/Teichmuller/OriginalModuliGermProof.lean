/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliTopologyProof
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticQuotientGermRing

/-! The original holomorphic point germs on the fixed-genus quotient form local domains. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ p)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "Q" => CompactGenusModuliSpace g
local notation "hfree" =>
  @LiZhongQC.s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => TeichmullerSpace.bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp


/-- This uses precisely the ambient pullback test in the original definition. -/
theorem originalModuliHolomorphicGermRing_local_domain (m : Q) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    let A := originalModuliHolomorphicGermRing R hg hgenus hΓ hp m
    IsLocalRing A ∧ IsDomain A := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  obtain ⟨⟨z, hz⟩, he⟩ :=
    (isQuotientMap_originalModuliBersProjection R hg hgenus hΓ hp).surjective m
  have hm := (originalModuliAmbientProjection_of_mem R hg hgenus hΓ hp z hz).trans he
  have hmap := map_nhds_originalModuliAmbientProjection R hg hgenus hΓ hp z hz
  rw [hm] at hmap
  let A := originalModuliNearHolomorphicRing R hg hgenus hΓ hp m
  refine ⟨QuotientGerm.isLocalRing_of_pullback (A := A) hmap hz hm (fun _ => Iff.rfl),
    QuotientGerm.isDomain_of_pullback (A := A) hmap ?_⟩
  rintro f ⟨U, _, hu, hf⟩
  exact hf z hz (hm ▸ hu)

end LowDimensionalTopology.Geometry.Teichmuller
