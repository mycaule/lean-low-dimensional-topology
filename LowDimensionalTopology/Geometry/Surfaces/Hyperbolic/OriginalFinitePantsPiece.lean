/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutComponents

/-! Per-piece data and the point fibres used to account for the retained boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Geometry.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

/-- All local geometric and metric requirements on one actual original piece,
including its ambient labels. -/
structure OriginalFinitePantsPiece (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (L : Set (Set Y)) (i : C(S, Y)) (j : HubbardPieceIndex C) where
  piece : OriginalIntrinsicCutCompletion G j.val
  model : OriginalGeneralizedPantsModel
  equivalence : piece.Completed ≃ₜ model.Core
  distance_eq : letI := piece.completedMetric
                ∀ a b : piece.Completed, edist a b = model.lengthInf (equivalence a) (equivalence b)
  interior_eq : equivalence '' (piece.inclusion '' {x : j.val | x.val ∈ U}) = model.openCore
  cuffs : Fin model.cuffs → C(Circle, piece.Completed)
  cuffs_injective : ∀ k, Function.Injective (cuffs k)
  cuffs_disjoint : Pairwise (fun k l => Disjoint (range (cuffs k)) (range (cuffs l)))
  cuffs_cover : (⋃ k, range (cuffs k)) = (piece.inclusion '' {x : j.val | x.val ∈ U})ᶜ
  projection_geodesic : ∀ k, Function.Injective (piece.project.comp (cuffs k)) ∧
    OriginalGeodesicCircleImage G (piece.project.comp (cuffs k))
  label : ∀ k, i '' range (piece.project.comp (cuffs k)) ∈ L

/-- Count preimages before labelling cut cuffs, on the disjoint union of the actual
original metric completions. -/
abbrev originalFinitePantsFiber
    (B : ∀ j : HubbardPieceIndex C, OriginalFinitePantsPiece G L i j) (x : S) :=
  Σ j : HubbardPieceIndex C, {a : (B j).piece.Completed // (B j).piece.project a = x}

end LowDimensionalTopology.Geometry.Surfaces
