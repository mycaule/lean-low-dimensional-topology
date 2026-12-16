/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicMulticurveMaximalExtension
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedHubbardPantsAlternative

/-! # The full prescribed Hubbard decomposition on the original closed surface

The maximal extension contains every given circle literally. Every actual
Hubbard piece has its same exact-stabilizer completed pants alternative.
The resulting curve family is finite, so it has no residual limit leaves;
the half-plane choices are all empty. The full original decomposition body
is constructed on the unchanged hyperbolic model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller
open LowDimensionalTopology.Geometry.Teichmuller

/-- A finite family of actual circles has closed union and hence no
residual accumulation components in the original carrier. -/
theorem hubbardResidualComponents_eq_empty_of_finite
    {X : Type} [TopologicalSpace X] [T2Space X]
    (Y : Set (EssentialSimpleCircle X)) (hY : Y.Finite) :
    hubbardResidualComponents Y = ∅ := by
  have hclosed : IsClosed (hubbardCurveUnion Y) :=
    (hY.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
  ext D
  constructor
  · rintro ⟨x, hx, _hD⟩
    exact (hx.2 (hclosed.closure_eq ▸ hx.1)).elim
  · exact fun h => h.elim

/-- All actual Hubbard pieces of a maximal original circle family have
the full pants alternative. The same seeds and completion metrics are
chosen once, and the residual-boundary clause has its actual empty domain. -/
theorem closed_maximal_geodesicMulticurve_hubbardDecompositionBody
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {Y : Set (EssentialSimpleCircle X)} (hY : Maximal (IsGeodesicMulticurve M) Y) :
    HubbardDecompositionBody M Y := by
  classical
  let := R.t2Space
  have hfinite := original_isMulticurve_finite R hg hgenus hY.1.1
  let L := (fun c : EssentialSimpleCircle X => range c.val) '' Y
  have hL : IsGeodesicDecomposingSystem M L :=
    maximal_geodesicMulticurve_trace_decomposingSystem hY
  have hUnion : hubbardCurveUnion Y = ⋃₀ L := by
    dsimp only [L]
    ext x
    simp [hubbardCurveUnion]
  have hclosed : IsClosed (hubbardCurveUnion Y) :=
    (hfinite.isCompact_biUnion fun c _ => isCompact_range c.val.continuous).isClosed
  have hpieces : hubbardPieces Y = geodesicComplementComponents L := by
    change geodesicComplementComponents {closure (hubbardCurveUnion Y)} = _
    rw [hclosed.closure_eq]
    unfold geodesicComplementComponents
    simp only [sUnion_singleton, hUnion]
  have hp (P : HubbardPieceIndex Y) : P.val ∈ geodesicComplementComponents L :=
    hpieces ▸ P.property
  have hs (P : HubbardPieceIndex Y) : Nonempty (M.discCover ⁻¹' P.val) := by
    obtain ⟨x, hx⟩ := (isConnected_of_mem_geodesicComplementComponents L (hp P)).nonempty
    obtain ⟨u, hu⟩ := M.discCover_surjective x
    refine ⟨⟨u, ?_⟩⟩
    change M.discCover u ∈ P.val
    rw [hu]
    exact hx
  let seeds (P : HubbardPieceIndex Y) := Classical.choice (hs P)
  choose completed hpants using fun P : HubbardPieceIndex Y =>
    hL.exists_hubbardPantsCompletion R hg hgenus P.val (hp P) (seeds P)
  refine ⟨seeds, completed, fun _ => none, fun P => Or.inl (hpants P), ?_⟩
  intro D hD
  rw [hubbardResidualComponents_eq_empty_of_finite Y hfinite] at hD
  exact hD.elim

/-- Preserve an entire prescribed actual geodesic multicurve, producing a
finite maximal extension and its full original Hubbard decomposition body. -/
theorem IsGeodesicMulticurve.exists_closed_hubbard_decomposition
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {F : Set (EssentialSimpleCircle X)} (hF : IsGeodesicMulticurve M F) :
    ∃ Y : Set (EssentialSimpleCircle X), F ⊆ Y ∧
      Maximal (IsGeodesicMulticurve M) Y ∧ Y.Finite ∧ HubbardDecompositionBody M Y := by
  obtain ⟨Y, hsub, hY⟩ := hF.exists_maximal_superset
  exact ⟨Y, hsub, hY, original_isMulticurve_finite R hg hgenus hY.1.1,
    closed_maximal_geodesicMulticurve_hubbardDecompositionBody R hg hgenus hY⟩

/-- The complete unchanged prescribed Hubbard statement holds on the
original closed genus-at-least-two model. Every specified circle is
retained, and all metric-completion and residual-boundary fields are supplied. -/
theorem hubbardFinitePrescribedDecomposition_of_closed_genus
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    HubbardFinitePrescribedDecomposition M := by
  intro _hsc _hcusp F _hfin hF
  obtain ⟨Y, hsub, hY, _hfinite, hbody⟩ := hF.exists_closed_hubbard_decomposition R hg hgenus
  exact ⟨Y, hsub, hY, hbody⟩

end LowDimensionalTopology.Geometry.Surfaces
