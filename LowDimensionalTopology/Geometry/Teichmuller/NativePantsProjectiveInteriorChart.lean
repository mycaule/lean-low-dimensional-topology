/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsIntersectionMinCoordinates
public import LowDimensionalTopology.Geometry.Surfaces.PantsSpectrumConeProjective

/-! The interior of the original projective pants collar chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) (Nat.lt_of_succ_le hg) e m))
    {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → EssentialSimpleCircle X)

/-- Original Fricke points whose selected pants lengths are all greater than one. -/
def nativePantsThickFrickeDomain : Set (nativeFrickeImage hA) :=
  {t | ∀ j, 1 < (frickeMarkedLengthSpectrum R hg hgenus hA t (L j).freeClass : ℝ)}

/-- The actual projectivized original length spectra of this same thick domain. -/
def nativePantsThickProjectiveDomain (a₀ : EssentialSimpleFreeClass X) :
    Set (ProjectiveNonnegativeSpectrum X) :=
  frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀ ''
    nativePantsThickFrickeDomain R hg hgenus hA L

/-- The projective thick length domain retains the unique original unscaled
length spectrum and every original pants coordinate. -/
def nativePantsProjectiveLengthRestriction (a₀ : EssentialSimpleFreeClass X) :
    nativePantsThickProjectiveDomain R hg hgenus hA L a₀ ≃ₜ
      pantsSpectrumThickPart (nativeNonnegativeLengthImage R hg hgenus hA) L 1 :=
  ((isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀).homeomorphImage
    (nativePantsThickFrickeDomain R hg hgenus hA L)).symm.trans
    ((nativeNonnegativeLengthHomeomorph R hg hgenus hA).subtype (fun _ => Iff.rfl))

omit [Fintype ι] [Nonempty ι] in
@[simp] theorem nativePantsProjectiveLengthRestriction_apply_image
    (a₀ : EssentialSimpleFreeClass X) (t : nativeFrickeImage hA)
    (ht : t ∈ nativePantsThickFrickeDomain R hg hgenus hA L) :
    nativePantsProjectiveLengthRestriction R hg hgenus hA L a₀
      ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀ t, ⟨t, ht, rfl⟩⟩ =
        ⟨nativeNonnegativeLengthHomeomorph R hg hgenus hA t, ht⟩ := by
  let H := (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀).homeomorphImage
    (nativePantsThickFrickeDomain R hg hgenus hA L)
  let K : nativePantsThickFrickeDomain R hg hgenus hA L ≃ₜ
      pantsSpectrumThickPart (nativeNonnegativeLengthImage R hg hgenus hA) L 1 :=
    (nativeNonnegativeLengthHomeomorph R hg hgenus hA).subtype (fun _ => Iff.rfl)
  change K (H.symm (H ⟨t, ht⟩)) = _
  rw [H.symm_apply_apply]
  rfl

/-- Boundary rays with strictly positive selected pants coordinates. -/
def nativePantsBoundaryDomain : Set (ProjectiveNonnegativeSpectrum X) :=
  originalThurstonBoundary R hg hgenus ∩
    finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)

/-- Flatten the exact two ray conditions without changing their values. -/
def nativePantsBoundaryFlattenHomeomorph :
    pantsBoundaryRayDomain R hg hgenus L ≃ₜ nativePantsBoundaryDomain R hg hgenus L :=
  (pantsSpectrumConeProjectiveHomeomorph R hg hgenus Finset.univ (fun j => (L j).freeClass)).trans
    (Homeomorph.setCongr (projectivize_positivePantsSpectrumCone R hg hgenus
      Finset.univ (fun j => (L j).freeClass)))

omit [Nonempty ι] in
@[simp] theorem nativePantsBoundaryFlattenHomeomorph_apply_val
    (w : pantsBoundaryRayDomain R hg hgenus L) :
    (nativePantsBoundaryFlattenHomeomorph R hg hgenus L w).val = w.val.val := rfl

/-- Restrict the single original pants chart, then retain its exact projective
ray and reciprocal minimum pants length. The source and ray domain are both
literal subsets of the original projective spectrum space. -/
def nativePantsProjectiveInteriorChart
    (q : nativeNonnegativeLengthImage R hg hgenus hA ≃ₜ
      pantsIntersectionSpectrumDomain R hg hgenus L)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (a₀ : EssentialSimpleFreeClass X) :
    nativePantsThickProjectiveDomain R hg hgenus hA L a₀ ≃ₜ
      nativePantsBoundaryDomain R hg hgenus L × Ioo (0 : ℝ) 1 :=
  (nativePantsProjectiveLengthRestriction R hg hgenus hA L a₀).trans
    ((pantsChartRestriction L q hq 1).trans
      ((pantsIntersectionMinCoordinates R hg hgenus L).trans
        (Homeomorph.prodCongr (nativePantsBoundaryFlattenHomeomorph R hg hgenus L)
          (Homeomorph.refl _))))

/-- The first interior coordinate is the actual projective image under the
same original pants spectrum chart. -/
theorem nativePantsProjectiveInteriorChart_fst_image
    (q : nativeNonnegativeLengthImage R hg hgenus hA ≃ₜ
      pantsIntersectionSpectrumDomain R hg hgenus L)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (a₀ : EssentialSimpleFreeClass X) (t : nativeFrickeImage hA)
    (ht : t ∈ nativePantsThickFrickeDomain R hg hgenus hA L) :
    (nativePantsProjectiveInteriorChart R hg hgenus hA L q hq a₀
      ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀ t, ⟨t, ht, rfl⟩⟩).1.val =
        projectivizeNonnegativeSpectrum
          ⟨(q (nativeNonnegativeLengthHomeomorph R hg hgenus hA t)).val, by
            intro he
            exact (q (nativeNonnegativeLengthHomeomorph R hg hgenus hA t)).property.1.2
              (mem_singleton_iff.mpr he)⟩ := by
  change (pantsIntersectionMinCoordinates R hg hgenus L
    (pantsChartRestriction L q hq 1
      (nativePantsProjectiveLengthRestriction R hg hgenus hA L a₀
        ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀ t, ⟨t, ht, rfl⟩⟩))).1.val.val = _
  rw [nativePantsProjectiveLengthRestriction_apply_image R hg hgenus hA L a₀ t ht]
  rfl

/-- The second interior coordinate is exactly the reciprocal minimum of the
original unscaled pants lengths, because the same chart preserves them all. -/
theorem nativePantsProjectiveInteriorChart_snd_image
    (q : nativeNonnegativeLengthImage R hg hgenus hA ≃ₜ
      pantsIntersectionSpectrumDomain R hg hgenus L)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (a₀ : EssentialSimpleFreeClass X) (t : nativeFrickeImage hA)
    (ht : t ∈ nativePantsThickFrickeDomain R hg hgenus hA L) :
    (nativePantsProjectiveInteriorChart R hg hgenus hA L q hq a₀
      ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀ t, ⟨t, ht, rfl⟩⟩).2.val =
        (testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass)
          (positiveSpectrumToNonnegative (frickeMarkedLengthSpectrum R hg hgenus hA t)))⁻¹ := by
  change (pantsIntersectionMinCoordinates R hg hgenus L
    (pantsChartRestriction L q hq 1
      (nativePantsProjectiveLengthRestriction R hg hgenus hA L a₀
        ⟨frickeProjectiveMarkedLengthSpectrum R hg hgenus hA a₀ t, ⟨t, ht, rfl⟩⟩))).2.val = _
  rw [nativePantsProjectiveLengthRestriction_apply_image R hg hgenus hA L a₀ t ht,
    pantsIntersectionMinCoordinates_snd_val]
  congr 1
  apply congrArg (Finset.univ.inf' Finset.univ_nonempty)
  funext j
  exact hq _ j

/-- Inverting the interior chart gives the unique minimum-one boundary
representative scaled by reciprocal height under the same original chart. -/
theorem nativePantsProjectiveInteriorChart_inverse_q_val
    (q : nativeNonnegativeLengthImage R hg hgenus hA ≃ₜ
      pantsIntersectionSpectrumDomain R hg hgenus L)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (a₀ : EssentialSimpleFreeClass X) (w : nativePantsBoundaryDomain R hg hgenus L)
    (t : Ioo (0 : ℝ) 1) :
    (q (nativePantsProjectiveLengthRestriction R hg hgenus hA L a₀
      ((nativePantsProjectiveInteriorChart R hg hgenus hA L q hq a₀).symm
        (w, t))).val).val =
      scaleNonnegativeSpectrumPositive ⟨t.val⁻¹, inv_pos.mpr t.property.1⟩
        (finiteSpectrumMinSection Finset.univ Finset.univ_nonempty
          (fun j => (L j).freeClass) ⟨w.val, w.property.2⟩).val := by
  let H := nativePantsProjectiveLengthRestriction R hg hgenus hA L a₀
  let u := (pantsIntersectionMinCoordinates R hg hgenus L).symm
    ((nativePantsBoundaryFlattenHomeomorph R hg hgenus L).symm w, t)
  change (q (H (H.symm ((pantsChartRestriction L q hq 1).symm u))).val).val = _
  rw [H.apply_symm_apply, pantsChartRestriction_symm_apply_val, q.apply_symm_apply]
  exact pantsIntersectionMinCoordinates_symm_val R hg hgenus L
    ((nativePantsBoundaryFlattenHomeomorph R hg hgenus L).symm w) t

end LowDimensionalTopology.Geometry.Teichmuller
