/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceReflectionGluing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPairedNegativeBoundary
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNClosedPantsClockCorrection
public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardClosedPantsNegativeClocks

/-! A genuine negative global reference map preserving each original
cuff trace. Negative boundary changes are paired by actual conjugation,
extended using actual collars and glued on the original finite quotient.
The unchanged interior reflection germ proves its actual negative sign. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

private theorem core_cuff_parameter_range_iff
    {Y : Type} [TopologicalSpace Y] {S : RiemannSurface Y}
    {N : HyperbolicSurfaceModel S} (U : Set Y) (q : OriginalClosedGeodesic N)
    (ht : range q.curve ⊆ closure U) (z : closure U) :
    z ∈ range (originalPantsCuffParameter U q ht) ↔ z.val ∈ range q.curve := by
  constructor
  · rintro ⟨t, rfl⟩
    exact original_cuff_period_mem_trace q t
  · rintro ⟨t, ht⟩
    exact ⟨(t : AddCircle (1 : ℝ)), Subtype.ext ht⟩

set_option maxHeartbeats 400000 in
private theorem reference_labelled_circle_clocks
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) :
    ∃ (C : ∀ a, closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion)
      (κ : ∀ s : Fin (3 * g - 3) × Fin 2,
        Circle ≃ₜ range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2)),
      ∀ s v, C (inc.copy s).1 (κ s v).val = pantsBoundaryClock (inc.copy s).2 v := by
  let (a : Fin (2 * g - 2)) : T2Space (D.pants a).Extension := (D.pants a).riemannSurface.t2Space
  have hex (a : Fin (2 * g - 2)) := D.exists_labelled_closed_pants_homeomorph R hg hR a
  choose C hC using hex
  have hlabel (a : Fin (2 * g - 2)) (i : Fin 3) (z : closure (D.pants a).kernel) :
      z ∈ range (D.referenceCuffParameter a i) ↔ (C a z).val ∈ pantsModelBoundaryCircle i :=
    (core_cuff_parameter_range_iff _ _ _ z).trans (hC a i z)
  let K (a : Fin (2 * g - 2)) (i : Fin 3) :
      range (D.referenceCuffParameter a i) ≃ₜ
        {z : pantsClosedPlanarRegion | z.val ∈ pantsModelBoundaryCircle i} :=
    (C a).subtype (hlabel a i)
  let κ (s : Fin (3 * g - 3) × Fin 2) :=
    (pantsBoundaryClockHomeomorph (inc.copy s).2).trans (K (inc.copy s).1 (inc.copy s).2).symm
  have hκ (s : Fin (3 * g - 3) × Fin 2) (v : Circle) :
      C (inc.copy s).1 ((κ s v).val) = pantsBoundaryClock (inc.copy s).2 v := by
    exact congrArg Subtype.val ((K (inc.copy s).1 (inc.copy s).2).apply_symm_apply
      (pantsBoundaryClockHomeomorph (inc.copy s).2 v))
  exact ⟨C, κ, hκ⟩

set_option maxHeartbeats 1800000 in
/-- Every actual original reference pants realization admits an actual
negative homeomorphism preserving EVERY original labelled cuff trace.
Neither a global reflection nor a boundary extension is an input. -/
theorem OriginalFNRealization.exists_cuff_preserving_negative_homeomorph
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) :
    ∃ J : X ≃ₜ X,
      (∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve) ∧
      (let := R.t2Space
       let := R.toRiemannAtlas.toChartedSpace
       R.toRiemannSurface.complexHomologicalOrientation.comap J.isOpenEmbedding ≠
         R.toRiemannSurface.complexHomologicalOrientation) := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let (a : Fin (2 * g - 2)) : T2Space (D.pants a).Extension := (D.pants a).riemannSurface.t2Space
  obtain ⟨C, κ, hκ⟩ := reference_labelled_circle_clocks R hg hR D
  let B (s : Fin (3 * g - 3) × Fin 2) : Type :=
    range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2)
  let r (j : Fin (3 * g - 3)) := pantsReflectionCircleMap (inc.copy (j, 0)).2
  let b := pairedNegativeBoundary (B := B) D.referenceCoreBoundaryMap κ r
  let h := pairedNegativeBoundaryClock (B := B) D.referenceCoreBoundaryMap κ r
  have hdeg (s : Fin (3 * g - 3) × Fin 2) : Homeomorph.circleOrientationHom (h s) = -1 :=
    pairedNegativeBoundaryClock_orientation (B := B) D.referenceCoreBoundaryMap κ r
      (fun j => pantsReflectionCircleMap_orientation _) s
  let clocks (a : Fin (2 * g - 2)) (i : Fin 3) := h (inc.copy.symm (a, i))
  have hext (a : Fin (2 * g - 2)) := by
    let := D.closedPantsChartedSpace a
    exact exists_standard_pants_negative_clock_extension (C a) (clocks a)
      (fun i => hdeg (inc.copy.symm (a, i)))
  choose Jstd hJclock V hV h0V hJV using hext
  let E (a : Fin (2 * g - 2)) := (C a).trans ((Jstd a).trans (C a).symm)
  have hEpoint (a : Fin (2 * g - 2)) (z : closure (D.pants a).kernel) :
      C a (E a z) = Jstd a (C a z) := (C a).apply_symm_apply _
  have hEb (s : Fin (3 * g - 3) × Fin 2)
      (z : range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2)) :
      E (inc.copy s).1 z.val = (b s z).val := by
    obtain ⟨v, rfl⟩ := (κ s).surjective z
    apply (C (inc.copy s).1).injective
    rw [hEpoint, hκ]
    have hh := hJclock (inc.copy s).1 (inc.copy s).2 v
    have hi : inc.copy.symm ((inc.copy s).1, (inc.copy s).2) = s := inc.copy.symm_apply_apply s
    change Jstd (inc.copy s).1 (pantsBoundaryClock (inc.copy s).2 v) =
      pantsBoundaryClock (inc.copy s).2 (h (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)) v) at hh
    rw [hi] at hh
    rw [hh, ← pairedNegativeBoundaryClock_point (B := B) D.referenceCoreBoundaryMap κ r s v]
    exact (hκ s (h s v)).symm
  have hpair := pairedNegativeBoundary_pair (B := B) D.referenceCoreBoundaryMap κ r
  let J := D.referenceClosedPantsHomeomorph E b hEb hpair
  have himages := D.referenceClosedPantsHomeomorph_cuff_image E b hEb hpair
  let a₀ : Fin (2 * g - 2) := ⟨0, by omega⟩
  let O := D.closedPantsOpenHomeomorph a₀ (C a₀)
  let P : pantsPlanarRegion → X := fun z => (D.pants a₀).projection (O.symm z).val
  have hP : IsOpenEmbedding P :=
    (D.pants a₀).projection_openKernel_isOpenEmbedding.comp O.symm.isOpenEmbedding
  let incl : pantsPlanarRegion → pantsClosedPlanarRegion :=
    fun z => ⟨z.val, pantsPlanarRegion_subset_closed z.property⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  let z₀ : pantsPlanarRegion := ⟨0, by norm_num [pantsPlanarRegion]⟩
  have hOi (z : pantsPlanarRegion) :
      C a₀ ⟨(O.symm z).val, subset_closure (O.symm z).property⟩ = incl z := by
    apply Subtype.ext
    have hh := D.closedPantsOpenHomeomorph_apply a₀ (C a₀) (O.symm z)
    change (O (O.symm z)).val = _ at hh
    rw [O.apply_symm_apply] at hh
    exact hh.symm
  have hOinv (z : pantsPlanarRegion) :
      (C a₀).symm (incl z) = ⟨(O.symm z).val, subset_closure (O.symm z).property⟩ := by
    apply (C a₀).injective
    rw [(C a₀).apply_symm_apply, hOi]
  have hprojection (z : pantsPlanarRegion) :
      J (P z) = (D.pants a₀).projection ((C a₀).symm (Jstd a₀ (incl z))).val := by
    have hh := D.referenceClosedPantsHomeomorph_projection E b hEb hpair a₀
      ⟨(O.symm z).val, subset_closure (O.symm z).property⟩
    change J (P z) = (D.pants a₀).projection ((C a₀).symm
      (Jstd a₀ (C a₀ ⟨(O.symm z).val, subset_closure (O.symm z).property⟩))).val at hh
    rwa [hOi] at hh
  have hlocal : ∀ᶠ z in 𝓝 z₀, J (P z) = P (pantsPlanarReflection z) := by
    have hnear : ∀ᶠ z in 𝓝 z₀, incl z ∈ V a₀ :=
      hincl.continuousAt.eventually ((hV a₀).mem_nhds (h0V a₀))
    filter_upwards [hnear] with z hz
    rw [hprojection, hJV a₀ (incl z) hz]
    have he : pantsClosedPlanarReflection (incl z) = incl (pantsPlanarReflection z) := rfl
    rw [he, hOinv]
  exact ⟨J, himages, not_preserves_homologicalOrientation_of_local_pants_reflection
    R.toRiemannSurface.complexHomologicalOrientation J P hP hlocal⟩

end LowDimensionalTopology.Geometry.Teichmuller
