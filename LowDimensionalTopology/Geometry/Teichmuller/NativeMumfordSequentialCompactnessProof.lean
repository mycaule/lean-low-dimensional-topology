/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ThickRemarking
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DeckAutomorphismRealization
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrum
public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup
public import LowDimensionalTopology.Geometry.Teichmuller.NativeTeichmullerMetric
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleGenusBridge

/-! Mumford sequential compactness for the native marked quotient.
An actual bounded family of marked spectra lies in a compact box of
strictly positive coordinates. Properness supplies the compact lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Filter

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

/-- Thick native marked surfaces are sequentially compact modulo the
original mapping class action for the full-log quasiconformal metric. -/
theorem nativeMumfordSequentialCompactness_proved :
    let metric : MetricSpace (TeichmullerSpace.{0, 0} R) :=
      TeichmullerSpace.fromQCMetricSpace R hg hgenus
    letI : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∀ points : ℕ → TeichmullerSpace.{0, 0} R,
      (∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (c : EssentialSimpleFreeClass X),
        δ < (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus (points n) c : ℝ)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∃ (χ : ℕ → MappingClassGroup R) (q : TeichmullerSpace.{0, 0} R),
          Tendsto (fun n => χ n • points (σ n)) atTop (𝓝 q) := by
  let mT := TeichmullerSpace.qcMetricSpace R hg hgenus
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ points h
  obtain ⟨δ, hδ, hs⟩ := h
  have hg' := Nat.succ_le_of_lt hg
  let B := (R.hyperbolicOfGenusGeTwo hg' hgenus).model
  choose m hm using fun n => Quotient.exists_rep (points n)
  have hm' (n) : TeichmullerSpace.mk (m n) = points n := hm n
  obtain ⟨σ, hσ, χ, hχ⟩ := ThickMarking.bounded_spectra R hg' hgenus B m
    (exists_homeomorph_realizing_deck_automorphism R hg' hgenus B) hδ
    (by intro n c; rw [hm']; exact hs n c)
  choose C hC using hχ
  let b : EssentialSimpleFreeClass X → Ioi (0 : ℝ) := fun c =>
    ⟨max δ (C c), hδ.trans_le (le_max_left _ _)⟩
  let K : Set (PositiveSpectrum X) := {s | ∀ c, s c ∈ Icc (⟨δ, hδ⟩ : Ioi (0 : ℝ)) (b c)}
  have hK : IsCompact K := by
    refine isCompact_pi_infinite fun c => ?_
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' Icc (⟨δ, hδ⟩ : Ioi (0 : ℝ)) (b c) = Icc δ (b c).val := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hδ.trans_le hx.1⟩, hx, rfl⟩
    rw [he]
    exact isCompact_Icc
  let L := markedLengthSpectrum R hg' hgenus
  have hp : IsProperMap L := (markedLengthSpectrum_embeddings R hg' hgenus).2.1.2
  have hpre : IsCompact (L ⁻¹' K) := hp.isCompact_preimage hK
  let y := fun n => χ n • points (σ n)
  have hy (n : ℕ) : y n ∈ L ⁻¹' K := by
    change L (χ n • points (σ n)) ∈ K
    rw [← hm']
    intro c
    exact ⟨(hC c n).1, (hC c n).2.trans (le_max_right _ _)⟩
  obtain ⟨q, _, τ, hτ, hq⟩ := hpre.isSeqCompact hy
  exact ⟨σ ∘ τ, hσ.comp hτ, χ ∘ τ, q, hq⟩

end LowDimensionalTopology.Geometry.Teichmuller
