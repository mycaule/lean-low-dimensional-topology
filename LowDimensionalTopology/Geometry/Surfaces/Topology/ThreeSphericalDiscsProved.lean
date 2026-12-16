/-
Released under Apache 2.0 license as described in the file LICENSE.

The finite disc-matching theorem is by MohammadTaghi Hajiaghayi and
Mahdi JafariRaviz, with the Lean 4.36 port by Lean Pool contributors:
https://github.com/LeanPool/lean-pool/blob/dfedc5af120a65cceeb2fc10f2f6c3973ab085fe/LeanPool/GraphMinor/Surface/DiscMatch.lean
Its selected source closure retains its original copyright and licence headers.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.SphericalDiscSphere
public import LeanPool.GraphMinor.Surface.DiscMatch
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Matching the original three closed discs on the sphere

The imported finite-family theorem applies to arbitrary topological closed
discs. Its disc model is the real plane's closed unit ball. The bridge below
uses the standard real-linear isometry with the complex plane, then the given
embedding's own homeomorphism onto its entire image.

The ambient space remains the original unit two-sphere. Its ordinary
stereographic charts supply the open-disc neighbourhoods required by the
imported closed-surface predicate. No boundary parametrization, orientation,
polygonality or local-flatness certificate is added to the original statement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric

namespace LowDimensionalTopology.Geometry.Surfaces

private def graphMinorClosedDiscHomeomorph :
    ↥GraphMinor.Surface.ClosedUnitDisc ≃ₜ Complex.UnitClosedDisc where
  toFun x := Complex.UnitClosedDisc.mk (GraphMinor.Surface.complexPlane.symm x.val) (by
    simpa only [LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp x.property)
  invFun z := ⟨GraphMinor.Surface.complexPlane (z : ℂ), mem_closedBall_zero_iff.mpr (by
    rw [LinearIsometryEquiv.norm_map]
    exact z.norm_le_one)⟩
  left_inv x := Subtype.ext (GraphMinor.Surface.complexPlane.apply_symm_apply x.val)
  right_inv z := Complex.UnitClosedDisc.coe_injective
    (GraphMinor.Surface.complexPlane.symm_apply_apply (z : ℂ))
  continuous_toFun :=
    (GraphMinor.Surface.complexPlane.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (GraphMinor.Surface.complexPlane.continuous.comp
      Complex.UnitClosedDisc.continuous_coe).subtype_mk _

private theorem sphericalDiscSphere_isClosedSurface :
    GraphMinor.Surface.IsClosedSurface SphericalDiscSphere := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro x
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have ht : c.target = univ := by
    change (stereographic' 2 (-x)).target = univ
    exact stereographic'_target _
  refine ⟨c.source, c.open_source, mem_chart_source (EuclideanSpace ℝ (Fin 2)) x, ?_⟩
  exact ⟨c.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr ht).trans
      ((Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).trans Homeomorph.unitBall))⟩

/-- The original strong three-disc statement: arbitrary ordered triples of
embedded closed discs with disjoint whole images admit an ambient sphere
homeomorphism matching the same indices. -/
theorem threeSphericalDiscs_proved :
  ∀ e f : Fin 3 → Complex.UnitClosedDisc → SphericalDiscSphere,
    (∀ i, Topology.IsEmbedding (e i)) →
    (∀ i, Topology.IsEmbedding (f i)) →
    Pairwise (fun i j => Disjoint (Set.range (e i)) (Set.range (e j))) →
    Pairwise (fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) →
    ∃ h : SphericalDiscSphere ≃ₜ SphericalDiscSphere,
      ∀ i, h '' Set.range (e i) = Set.range (f i) := by
  let : ConnectedSpace SphericalDiscSphere := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  intro e f he hf hee hff
  have hE (i : Fin 3) : GraphMinor.Surface.IsClosedDisc (range (e i)) :=
    ⟨graphMinorClosedDiscHomeomorph.trans (he i).toHomeomorph⟩
  have hF (i : Fin 3) : GraphMinor.Surface.IsClosedDisc (range (f i)) :=
    ⟨graphMinorClosedDiscHomeomorph.trans (hf i).toHomeomorph⟩
  obtain ⟨h, hh, _⟩ := GraphMinor.Surface.exists_disc_family_match
    (κ := Fin 0) sphericalDiscSphere_isClosedSurface
    (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (by intro k; exact Fin.elim0 k)
    (fun i => range (e i)) (fun i => range (f i)) hE hF hee hff
    (by intro i k; exact Fin.elim0 k) (by intro i k; exact Fin.elim0 k)
  exact ⟨h, hh⟩

end LowDimensionalTopology.Geometry.Surfaces
