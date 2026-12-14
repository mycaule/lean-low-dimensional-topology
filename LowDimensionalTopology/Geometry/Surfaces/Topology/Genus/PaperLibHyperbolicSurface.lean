/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses google-deepmind/formal-papers, pinned commit
e40841e338ca701766205118b02a9f4339ceef94,
PaperLib/Topology/SurfaceMappingClass/HyperbolicRealization.lean.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedEulerCharacteristic
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization

/-! # The original handle genus of the actual PaperLib hyperbolic surface -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Topology
open scoped Manifold ContDiff MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti.UpperHalfPlane

/-- The existing quotient charts are analytic, since every actual
projective deck transformation is complex analytic. -/
theorem paperLibHyperbolicSurface_isManifold_analytic {g : ℕ} (hg : 2 ≤ g) :
    IsManifold 𝓘(ℂ) ω (HyperbolicSurface hg) := by
  let : ContMDiffConstSMul 𝓘(ℂ) ω PSL(2, ℝ) UpperHalfPlane :=
    ⟨fun q => QuotientGroup.induction_on q fun A => by
      simpa only [UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.toGL_smul] using
        UpperHalfPlane.contMDiff_smul (n := ω)
          (g := Matrix.SpecialLinearGroup.toGL A) (by simp)⟩
  infer_instance

/-- The standard explicit Fuchsian quotient, with its genuine analytic atlas. -/
def paperLibClosedHyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    ClosedRiemannSurface (HyperbolicSurface hg) := by
  let := paperLibHyperbolicSurface_isManifold_analytic hg
  exact { toRiemannSurface := RiemannSurface.ofManifold _, compactSpace := inferInstance }

/-- The actual standard quotient has the same handle genus, as follows
from its independent Euler characteristic computation. -/
theorem paperLibClosedHyperbolicSurface_hasGenus {g : ℕ} (hg : 2 ≤ g) :
    (paperLibClosedHyperbolicSurface hg).HasGenus g :=
  (paperLibClosedHyperbolicSurface hg).hasGenus_of_eulerChar g (eulerChar_hyperbolicSurface hg)

/-- Any original closed surface with the same handle genus is
homeomorphic to the actual explicit standard hyperbolic quotient. -/
theorem ClosedRiemannSurface.nonempty_homeomorph_paperLibHyperbolicSurface
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    Nonempty (X ≃ₜ HyperbolicSurface hg) := by
  obtain ⟨E⟩ := (ClosedRiemannSurface.hasGenus_iff R g).mp hgenus
  obtain ⟨F⟩ := (ClosedRiemannSurface.hasGenus_iff (paperLibClosedHyperbolicSurface hg) g).mp
    (paperLibClosedHyperbolicSurface_hasGenus hg)
  exact ⟨E.trans F.symm⟩

end LowDimensionalTopology.Geometry.Surfaces
