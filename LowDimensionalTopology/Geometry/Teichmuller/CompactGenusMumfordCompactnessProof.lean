/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeMumfordSequentialCompactnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.CompactGenusThickPartClosed
public import LowDimensionalTopology.Geometry.Teichmuller.CompactGenusModuliTopology
public import LowDimensionalTopology.Geometry.Teichmuller.CompactGenusThickPart
public import Mathlib.Topology.Compactness.CountablyCompact

/-! Compactness of the thick part for the full genus moduli topology.
We descend sequential compactness and use Lindelöfness from the finite
length embedding, without postulating a metric on the target quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Filter

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

/-- A lower bound for the full closed-geodesic systole bounds each
simple marked coordinate on every lift of the moduli point. -/
theorem markedLengthSpectrum_lower_of_mem_compactGenusThickPart
    {ε : ℝ} (t : TeichmullerSpace.{0, 0} R)
    (ht : TeichmullerSpace.toCompactGenusModuli R hgenus t ∈
      compactGenusThickPart (Nat.succ_le_of_lt hg) ε)
    (c : EssentialSimpleFreeClass X) :
    ε ≤ (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus t c : ℝ) := by
  obtain ⟨m, rfl⟩ := Quotient.exists_rep t
  obtain ⟨d, rfl⟩ := Quotient.exists_rep c
  let S := m.toCompactGenusSurface hgenus
  let := S.surface.compactSpace
  let M := (S.surface.hyperbolicOfGenusGeTwo (Nat.succ_le_of_lt hg) S.hasGenus).model
  have hs : ε ≤ originalHyperbolicSystole S.surface M :=
    (compactGenusThickPart_mk_iff _ ε S).mp ht
  obtain ⟨q, hq⟩ := M.exists_original_closed_geodesic_of_not_null _
    (essentialSimpleCircle_loop_not_null (d.mapHomeomorph m.marking.toHomeomorph))
  refine hs.trans ((csInf_le ?_ (show q.length.toReal ∈ originalClosedGeodesicLengthSpectrum M
    from ⟨q, rfl⟩)).trans_eq (markedLengthSpectrum_mk_eq R _ hgenus d m M q hq).symm)
  exact ⟨0, by rintro _ ⟨r, rfl⟩; exact r.length_toReal_pos.le⟩

/-- Compactness in the coinduced topology of the full original quotient,
with no separate positive smooth markability premise. -/
theorem compactGenusThickPart_isCompact (ε : ℝ) (hε : 0 < ε) :
    letI : TopologicalSpace (CompactGenusModuliSpace g) :=
      CompactGenusModuliSpace.qcTopology R hg hgenus
    IsCompact (compactGenusThickPart (Nat.succ_le_of_lt hg) ε) := by
  let mT := TeichmullerSpace.qcMetricSpace R hg hgenus
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace (CompactGenusModuliSpace g) :=
    CompactGenusModuliSpace.qcTopology R hg hgenus
  let π := TeichmullerSpace.toCompactGenusModuli R hgenus
  let A := compactGenusThickPart (Nat.succ_le_of_lt hg) ε
  have hπ : IsQuotientMap π :=
    CompactGenusModuliSpace.isQuotientMap_toCompactGenusModuli R hg hgenus
  have hl : IsLindelof A := by
    obtain ⟨_, he, _⟩ := (markedLengthSpectrum_embeddings R (Nat.succ_le_of_lt hg) hgenus).1
    let := he.secondCountableTopology
    have hpre : IsLindelof (π ⁻¹' A) := IsLindelof.of_coe
    simpa only [image_preimage_eq _ hπ.surjective] using hpre.image hπ.continuous
  have hs : IsSeqCompact A := by
    intro x hx
    choose t ht using fun n => hπ.surjective (x n)
    have hb (n : ℕ) (c : EssentialSimpleFreeClass X) :
        ε / 2 < (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus (t n) c : ℝ) := by
      apply (half_lt_self hε).trans_le
      apply markedLengthSpectrum_lower_of_mem_compactGenusThickPart R hg hgenus
      change π (t n) ∈ A
      rw [ht]
      exact hx n
    obtain ⟨σ, hσ, χ, q, hq⟩ :=
      nativeMumfordSequentialCompactness_proved R hg hgenus t ⟨_, half_pos hε, hb⟩
    have hlim : Tendsto (x ∘ σ) atTop (𝓝 (π q)) := by
      refine (hπ.continuous.continuousAt.tendsto.comp hq).congr' (Eventually.of_forall ?_)
      intro n
      exact ((TeichmullerSpace.toCompactGenusModuli_eq_iff_exists_mappingClass hgenus
        (t (σ n)) _).mpr ⟨χ n, rfl⟩).symm.trans (ht _)
    exact ⟨π q, (compactGenusThickPart_isClosed R hg hgenus ε).mem_of_tendsto
      hlim (Eventually.of_forall fun n => hx (σ n)), σ, hσ, hlim⟩
  exact hl.isCompact hs.isCountablyCompact

/-- The registered compactness statement follows on its exact domain. -/
theorem compactGenusMumfordCompactness_proved :
    letI : TopologicalSpace (CompactGenusModuliSpace g) :=
      CompactGenusModuliSpace.qcTopology R hg hgenus
    ∀ ε : ℝ, 0 < ε → IsCompact (compactGenusThickPart (Nat.succ_le_of_lt hg) ε) :=
  compactGenusThickPart_isCompact R hg hgenus

end LowDimensionalTopology.Geometry.Teichmuller
