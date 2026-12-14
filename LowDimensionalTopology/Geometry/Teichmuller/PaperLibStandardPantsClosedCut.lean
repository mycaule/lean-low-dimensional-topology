/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The closed-surface family finiteness input uses the project-local Kneser
adaptation of Google DeepMind's formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94. The actual Hubbard completion,
compactness and half-space atlas are the project's existing original-cut
constructions. See THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsFiniteness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutClassification

/-!
# Compact completed pieces of an actual original closed-surface cut

The original finite-cut construction previously required the caller to
supply finiteness of the entire geodesic family and compactness of each
component closure. On a closed surface of genus at least two, the proved
Kneser finiteness theorem and the original carrier's compactness produce
both facts. The resulting completion retains the literal `HubbardCut`
carrier, chosen lift, quotient topology and original BV length identity.

The maximal-system entry produces all actual complementary components
and their compact completed surfaces. Their genus, precise number of
intrinsic cuffs and pants recognition remain separate obligations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

/-- The full literal component family of any original simple geodesic cut
is finite, without a separate finiteness premise on the cut. -/
theorem original_closed_geodesicComplementComponents_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L) :
    (geodesicComplementComponents L).Finite :=
  finite_geodesicComplementComponents L
    (original_simpleGeodesicFamily_finite R hg hgenus hL) hL.2 hL.1

/-- Produce the genuine original-length metric completion for each actual
cut component in a closed genus-at-least-two surface. Finiteness of the
cut and convexity of the chosen lift are derived, rather than supplied. -/
def originalClosedGeodesicCutCompletion
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    HubbardCutCompletion M P s :=
  M.geodesicComplementCutCompletion L
    (original_simpleGeodesicFamily_finite R hg hgenus hL)
    (fun C hC => by
      obtain ⟨q, _hq, htrace⟩ := hL.1 C hC
      exact ⟨q, htrace⟩) P hP s

/-- The same produced completion is compact, projects onto the whole
original component closure and has genuine finite CW type and a compact
surface structure. No component-closure compactness premise is needed. -/
theorem originalClosedGeodesicCutCompletion_geometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    IsOpen P ∧ IsPathConnected P ∧
      CompactSpace (HubbardCut M P s) ∧
      range (originalClosedGeodesicCutCompletion R hg hgenus hL P hP s).projection = closure P ∧
      TauCeti.FiniteCWType (HubbardCut M P s) ∧
      GraphMinor.Surface.IsSurface (HubbardCut M P s) := by
  let := R.compactSpace
  have hfin := original_simpleGeodesicFamily_finite R hg hgenus hL
  have hcompact : IsCompact (closure P) := isClosed_closure.isCompact
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hL.1 C hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hfin hgeo P hP
  exact ⟨hopen, hconn,
    M.geodesicComplementCut_compactSpace P s L hfin hL.2 hL.1 hP hcompact,
    M.geodesicComplementCut_projection_range L hfin hL.2 hL.1 P hP s
      (originalClosedGeodesicCutCompletion R hg hgenus hL P hP s),
    M.geodesicComplementCut_finiteCWType L hfin hL.2 hL.1 P hP s hcompact,
    M.geodesicComplementCut_isSurface L hfin hL.2 hL.1 P hP s hcompact⟩

/-- Every actual maximal original geodesic cut has finitely many actual
components, each with a produced seed and a genuine compact original
Hubbard completion. The family, its components and its completions are
all the original literal objects used by the subsequent pants arguments. -/
theorem original_closed_decomposing_system_completed_pieces
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L) :
    L.Finite ∧ (geodesicComplementComponents L).Finite ∧
      ∀ P ∈ geodesicComplementComponents L,
        ∃ s : M.discCover ⁻¹' P, ∃ W : HubbardCutCompletion M P s,
          IsOpen P ∧ IsPathConnected P ∧ CompactSpace (HubbardCut M P s) ∧
          range W.projection = closure P ∧
          TauCeti.FiniteCWType (HubbardCut M P s) ∧
          GraphMinor.Surface.IsSurface (HubbardCut M P s) := by
  refine ⟨original_geodesicDecomposingSystem_finite R hg hgenus hL,
    original_closed_geodesicComplementComponents_finite R hg hgenus hL.1, ?_⟩
  intro P hP
  have hPcopy := hP
  obtain ⟨x, hx, hPx⟩ := hPcopy
  have hxP : x ∈ P := hPx ▸ mem_connectedComponentIn hx
  obtain ⟨u, hu⟩ := M.discCover_surjective x
  let s : M.discCover ⁻¹' P := ⟨u, by simpa only [mem_preimage, hu] using hxP⟩
  refine ⟨s, originalClosedGeodesicCutCompletion R hg hgenus hL.1 P hP s, ?_⟩
  exact originalClosedGeodesicCutCompletion_geometry R hg hgenus hL.1 P hP s

end LowDimensionalTopology.Geometry.Teichmuller
