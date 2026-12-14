/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ClosedAdjunctionTopology
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.Complex

/-! The compact surface obtained by adjoining closed disks along genuine, disjoint, round boundary charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


/-- A compact retained set equipped with disjoint boundary coordinates.
The exterior of each unit disk points into the retained surface. -/
structure RoundCoreCollars {X : Type} [TopologicalSpace X] (K : Set X) where
  compact : IsCompact K
  count : ℕ
  e : Fin count → OpenPartialHomeomorph ℂ X
  disjoint : Pairwise (fun i j => Disjoint (e i).target (e j).target)
  r : Fin count → ℝ
  one_lt : ∀ i, 1 < r i
  band : ∀ i, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ r i → z ∈ (e i).source
  side : ∀ i, ∀ z ∈ (e i).source, e i z ∈ K ↔ 1 ≤ ‖z‖
  boundary : frontier K = ⋃ i, e i '' Metric.sphere (0 : ℂ) 1

namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

/-- The closed disk used in each attaching piece. -/
abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

theorem circle_mem_source (i : Fin D.count) (z : Circle) : (z : ℂ) ∈ (D.e i).source :=
  D.band i z (by simp) (by simpa using (D.one_lt i).le)

theorem circle_mem_core (i : Fin D.count) (z : Circle) : D.e i z ∈ K :=
  (D.side i _ (D.circle_mem_source i z)).mpr (by simp)

/-- Attaching map on the original side. -/
def seam (p : Fin D.count × Circle) : K :=
  ⟨D.e p.1 p.2, D.circle_mem_core p.1 p.2⟩

/-- Attaching map on the disk side. -/
def rim {n : ℕ} (p : Fin n × Circle) : Fin n × Disk :=
  (p.1, ⟨p.2, Metric.sphere_subset_closedBall p.2.property⟩)

/-- The two sides are identified only along the prescribed seams. -/
abbrev Space := ClosedGluing D.seam rim

/-- The canonical map on the retained set. -/
def core : K → D.Space := ClosedGluing.inl

/-- The canonical map on the disk family. -/
def caps : Fin D.count × Disk → D.Space := ClosedGluing.inr

theorem core_seam (p : Fin D.count × Circle) : D.core (D.seam p) = D.caps (rim p) :=
  ClosedGluing.inl_apply_eq_inr_apply p

theorem seam_injective : Function.Injective D.seam := by
  rintro ⟨i, z⟩ ⟨j, w⟩ he
  have h : D.e i z = D.e j w := congrArg Subtype.val he
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (D.disjoint hn)
      ((D.e i).map_source (D.circle_mem_source i z))
      (h.symm ▸ (D.e j).map_source (D.circle_mem_source j w))
  subst j
  exact Prod.ext rfl (Subtype.ext ((D.e i).injOn (D.circle_mem_source i z)
    (D.circle_mem_source i w) h))

theorem rim_injective {n : ℕ} : Function.Injective (@rim n) := by
  intro p q he
  exact Prod.ext (congrArg (@Prod.fst (Fin n) Disk) he)
    (Subtype.ext (congrArg (fun a : Fin n × Disk => a.2.val) he))

theorem core_eq_caps_iff (x : K) (p : Fin D.count × Disk) :
    D.core x = D.caps p ↔ ∃ a, D.seam a = x ∧ rim a = p :=
  ClosedGluing.inl_eq_inr_iff D.seam_injective rim_injective

theorem core_injective : Function.Injective D.core :=
  ClosedGluing.inl_injective D.seam_injective rim_injective

theorem caps_injective : Function.Injective D.caps :=
  ClosedGluing.inr_injective D.seam_injective rim_injective

theorem core_union_caps : range D.core ∪ range D.caps = univ :=
  ClosedGluing.range_inl_union_range_inr

theorem compactSpace : CompactSpace D.Space := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp D.compact
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ClosedGluing.compact

variable [T2Space X]

theorem isClosedEmbedding_seam : IsClosedEmbedding D.seam := by
  apply Continuous.isClosedEmbedding _ D.seam_injective
  apply Continuous.subtype_mk
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have he : ∀ᶠ q : Fin D.count × Circle in 𝓝 p, q.1 = p.1 :=
    (isOpen_discrete ({p.1} : Set (Fin D.count))).preimage continuous_fst |>.mem_nhds
      (show p ∈ Prod.fst ⁻¹' ({p.1} : Set (Fin D.count)) from rfl)
  have hs : ContinuousAt (fun q : Fin D.count × Circle => (q.2 : ℂ)) p :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  exact (((D.e p.1).continuousAt (D.circle_mem_source p.1 p.2)).comp
    (f := fun q : Fin D.count × Circle => (q.2 : ℂ)) hs).congr
      (he.mono fun q h => by change D.e p.1 q.2 = D.e q.1 q.2; rw [h])

theorem isClosedEmbedding_rim {n : ℕ} : IsClosedEmbedding (@rim n) :=
  Continuous.isClosedEmbedding (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)) rim_injective

theorem t2Space : T2Space D.Space :=
  ClosedGluing.hausdorff D.isClosedEmbedding_seam isClosedEmbedding_rim

theorem isClosedEmbedding_core : IsClosedEmbedding D.core :=
  ClosedGluing.isClosedEmbedding_inl D.isClosedEmbedding_seam isClosedEmbedding_rim

theorem isClosedEmbedding_caps : IsClosedEmbedding D.caps :=
  ClosedGluing.isClosedEmbedding_inr D.isClosedEmbedding_seam isClosedEmbedding_rim

end RoundCoreCollars


end LowDimensionalTopology.Geometry.Surfaces
