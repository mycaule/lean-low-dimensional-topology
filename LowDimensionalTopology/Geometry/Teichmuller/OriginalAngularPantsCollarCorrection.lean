/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRadialPants

/-! Actual half-collar corrections on the completed source pants collar.
The map is descended from the literal elementary correction and restricted
to the same closed pants; preservation of both open and closed pants is
proved from the actual frontier. No target comparison is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The actual corrected point remains in the same open or closed pants. -/
theorem originalPants_half_correction_mem_iff
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {P : Set X}
    (hP : IsHyperbolicPairOfPants M P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (left c : Fin 2) (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let F := bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c
    (pQ (F z) ∈ P ↔ pQ z ∈ P) ∧ (pQ (F z) ∈ closure P ↔ pQ z ∈ closure P) := by
  obtain ⟨a, ha⟩ := bookAngularHalfCollarCorrection_exists_positive_radial_factor
    (canonicalBandWidth s hs) t left c z
  dsimp only
  rw [ha]
  exact originalPants_radial_mem_iff hP q hq hx htrace hp A Q s hs hAΓ hcov hQA z hz a

set_option backward.isDefEq.respectTransparency false in
/-- The source completed collar has a genuine self-homeomorphism with the
prescribed half-correction formula and preserved actual open interior. -/
theorem originalPants_exists_completed_collar_correction
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {P : Set X}
    (hP : IsHyperbolicPairOfPants M P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (left c : Fin 2) :
    let S := hCanonicalRegion (hLogDilationSL s)
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let U := pQ '' S
    ∃ H : {y : U // y.val ∈ closure P} ≃ₜ {y : U // y.val ∈ closure P},
      (∀ (z : S) (hz : pQ z ∈ closure P),
        (H ⟨⟨pQ z, z, z.property, rfl⟩, hz⟩).val.val =
          pQ (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z)) ∧
      ∀ y, (H y).val.val ∈ P ↔ y.val.val ∈ P := by
  let := R.toRiemannAtlas.toChartedSpace
  let S := hCanonicalRegion (hLogDilationSL s)
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let U := pQ '' S
  obtain ⟨H, hH⟩ := originalCuff_exists_canonical_collar_correction q hq hp A Q s hs
    hAΓ hcov hQA t left c
  have hmem (y : U) :
      ((H y).val ∈ P ↔ y.val ∈ P) ∧ ((H y).val ∈ closure P ↔ y.val ∈ closure P) := by
    obtain ⟨z, hz, he⟩ := y.property
    have hey : (⟨pQ z, z, hz, rfl⟩ : U) = y := Subtype.ext he
    have hsquare := hH ⟨z, hz⟩
    rw [hey] at hsquare
    rw [hsquare, ← he]
    exact originalPants_half_correction_mem_iff hP q hq hx htrace hp A Q s hs hAΓ hcov hQA
      t left c z hz
  let E : {y : U // y.val ∈ closure P} ≃ₜ {y : U // y.val ∈ closure P} :=
    H.subtype (fun y => (hmem y).2.symm)
  refine ⟨E, ?_, ?_⟩
  · intro z hz
    exact hH z
  · intro y
    exact (hmem y.val).1

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
