/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsPiece
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteCutPantsSignature
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutUniformCompletion

/-! Actual ambient components and canonical Hubbard cuts used on every side. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Unproved.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

namespace OriginalFiniteCutAmbient

variable (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)

/-- One original lift for every ambient component, including exterior pieces. -/
def seed (_D : OriginalFiniteCutAmbient G C M L i) (P : ↥(geodesicComplementComponents L)) :
    M.discCover ⁻¹' P.val := by
  classical
  exact Classical.choice (by
    obtain ⟨x, hx⟩ := (isConnected_of_mem_geodesicComplementComponents L P.property).nonempty
    obtain ⟨u, rfl⟩ := M.discCover_surjective x
    exact ⟨⟨u, hx⟩⟩)

theorem traces (D : OriginalFiniteCutAmbient G C M L i) :
    ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T := by
  intro T hT
  obtain ⟨q, _, he⟩ := D.geodesic T hT
  exact ⟨q, he⟩

/-- The common canonical choice on the whole ambient cut. -/
def fullCut (P : ↥(geodesicComplementComponents L)) :
    HubbardCutCompletion M P.val (D.seed P) :=
  M.geodesicComplementCutCompletion L D.finite D.traces P.val P.property (D.seed P)

/-- The actual index of an original piece in the ambient family. -/
def index (j : HubbardPieceIndex C) : ↥(geodesicComplementComponents L) :=
  ⟨D.openPiece j, D.openPiece_mem hfin j⟩

/-- The lift over a piece of the original surface. -/
abbrev lift (j : HubbardPieceIndex C) : M.discCover ⁻¹' D.openPiece j := D.seed (D.index hfin j)

/-- The completed cut over the open part of this same original piece. -/
abbrev cut (j : HubbardPieceIndex C) : HubbardCutCompletion M (D.openPiece j) (D.lift hfin j) :=
  D.fullCut (D.index hfin j)

include D in
theorem openPiece_area (j : HubbardPieceIndex C) :
    letI : MeasurableSpace Y := borel _
    letI : BorelSpace Y := ⟨rfl⟩
    M.areaMeasure (D.openPiece j) < ⊤ := by
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  exact (MeasureTheory.measure_mono (image_subset_range i _)).trans_lt D.area

include D hfin in
theorem openPiece_maximal (j : HubbardPieceIndex C) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y)) :
    ¬ range q.curve ⊆ D.openPiece j :=
  fun h => D.maximal q hq (h.trans (D.openPiece_subset hfin j))

/-- A completion of the actual partly retained piece identified isometrically
with its canonical ambient cut. -/
structure Realization (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)
    (j : HubbardPieceIndex C) where
  V : OriginalIntrinsicCutCompletion G j.val
  E : letI := V.completedMetric
      letI := (D.cut hfin j).cutMetric
      V.Completed ≃ᵢ HubbardCut M (D.openPiece j) (D.lift hfin j)
  project : ∀ a : V.Completed, i (V.project a) = (D.cut hfin j).projection (E a)
  interior : E '' (V.inclusion '' {x : j.val | x.val ∈ U}) = range (D.cut hfin j).inclusion

/-- A complete piece with all cuff data, retaining the actual representative
of its projection in the canonical ambient completion. -/
structure IdentifiedPiece (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)
    (j : HubbardPieceIndex C) where
  B : OriginalFinitePantsPiece G L i j
  e : B.piece.Completed ≃ₜ HubbardCut M (D.openPiece j) (D.lift hfin j)
  project : ∀ a : B.piece.Completed, i (B.piece.project a) = (D.cut hfin j).projection (e a)

end OriginalFiniteCutAmbient

end LowDimensionalTopology.Geometry.Surfaces
