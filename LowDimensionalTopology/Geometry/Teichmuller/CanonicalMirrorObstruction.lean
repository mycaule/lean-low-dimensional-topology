/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalMirrorCover
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalEndpointFrame

/-! A normalized ordered system on an actual original surface gives a
genuine negative ordered endpoint on its actual conjugate atlas, on the
same carrier and with the same polygon homeomorphism. This is an actual
obstruction to universal availability without an orientation convention;
it does not modify the original fixed-marking availability proposition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Complex
open scoped UpperHalfPlane OnePoint ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius GeneralQC

private def planeAxisReflection : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)

private theorem planeAxisReflection_involutive (z : ℂ) :
    planeAxisReflection (planeAxisReflection z) = z := by
  change -conj (-conj z) = z
  simp

private theorem canonicalAxisReflection_boundary_extension :
    LiZhongQC.IsHomeoExtension (LiZhongQC.liftToC canonicalAxisReflection)
      LiZhongQC.upperHalf LiZhongQC.upperHalf planeAxisReflection.onePointCongr := by
  have himage : planeAxisReflection '' LiZhongQC.upperHalf = LiZhongQC.upperHalf := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change 0 < w.im at hw
      change 0 < (-conj w).im
      simpa using hw
    · intro hz
      change 0 < z.im at hz
      refine ⟨planeAxisReflection z, ?_, planeAxisReflection_involutive z⟩
      change 0 < (-conj z).im
      simpa using hz
  have hh := LiZhongQC.s13x_de_isHomeoExtension_homeomorph planeAxisReflection LiZhongQC.upperHalf
  rw [himage] at hh
  refine ⟨?_, hh.2⟩
  intro z hz
  change ((-conj z : ℂ) : ExtendedComplex) =
    ((LiZhongQC.liftToC canonicalAxisReflection z : ℂ) : ExtendedComplex)
  apply OnePoint.coe_injective
  rw [LiZhongQC.h23l_liftToC_eq _ hz, canonicalAxisReflection_coe,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private theorem canonicalAxisReflection_SL_intertwines
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    canonicalAxisReflection (A • z) = hReflectedSL A • canonicalAxisReflection z := by
  have hh := congrArg (fun E : ℍ ≃ᵢ ℍ => E (canonicalAxisReflection z))
    (hReflectedSL_native_conjugation A)
  change canonicalAxisReflection (A • canonicalAxisReflection (canonicalAxisReflection z)) =
    hReflectedSL A • canonicalAxisReflection z at hh
  rw [canonicalAxisReflection_involutive] at hh
  exact hh

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- A genuine normalized reference produces an actual endpoint frame of
coordinate minus one in the literal conjugate atlas. Every ordered matrix,
the reflected basepoint and the entire original cover square are retained. -/
theorem NormalizedCanonicalFuchsianModel.exists_negative_mirror_endpointFrame
    (P : NormalizedCanonicalFuchsianModel hg e (MarkedRiemannSurface.refl R)) :
    ∃ F : OriginalCanonicalEndpointFrame (originalMirrorNative R.toSourceClosedRS) hg e,
      F.coordinate = -1 ∧ F.liftBase = canonicalAxisReflection P.liftBase ∧
      F.matrices = (fun d => hReflectedSL (P.matrices d)) ∧
      ∀ z : ℍ, F.model.halfPlaneCover (canonicalAxisReflection z) = P.model.halfPlaneCover z := by
  let Rm := originalMirrorNative R.toSourceClosedRS
  obtain ⟨N, hN⟩ := exists_canonicalMirror_halfPlane_model R P.model
  let a := canonicalAxisReflection P.liftBase
  have ha : N.halfPlaneCover a = e.symm (boundaryBase g).val :=
    (hN P.liftBase).trans P.liftBase_proj
  let δ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun d => hReflectedSL (P.matrices d)
  have hδ (d : Edge g) (z : ℍ) : δ d • z = N.markedPolygonEndpointDeck e a ha d • z := by
    obtain ⟨w, rfl⟩ := canonicalAxisReflection.surjective z
    rw [← canonicalAxisReflection_SL_intertwines, P.represents]
    exact (markedPolygonEndpointDeck_intertwines_same_cover_square P.model N e P.liftBase a
      P.liftBase_proj ha canonicalAxisReflection hN rfl d w).symm
  let := Rm.toRiemannAtlas.toChartedSpace
  let := Rm.compactSpace
  obtain ⟨Γ, hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  have hmem (d : Edge g) : δ d ∈ Γ := by
    apply (hΓ (δ d)).mpr
    intro z
    rw [hδ]
    exact deck.proj_smul _ z
  have hacts (d : Edge g) (z : ℍ) : canonicalAxisReflection (P.matrices d • z) =
      δ d • canonicalAxisReflection z := canonicalAxisReflection_SL_intertwines _ _
  obtain ⟨hc0, hc1, hcinf⟩ := LiZhongQC.s27l_mem_closure_01inf
  have hα := compact_deck_intertwiner_attracting hp
    (P.matrices (finalHandle hg, 0)) (δ (finalHandle hg, 0)) (hmem _)
    canonicalAxisReflection planeAxisReflection.onePointCongr
    canonicalAxisReflection_boundary_extension (hacts _) hc1 P.alpha_attracting
  have hβ := compact_deck_intertwiner_attracting_repelling hp
    (P.matrices (finalHandle hg, 1)) (δ (finalHandle hg, 1)) (hmem _)
    canonicalAxisReflection planeAxisReflection.onePointCongr
    canonicalAxisReflection_boundary_extension (hacts _) hcinf hc0 P.beta_attracting_repelling
  have hG1 : planeAxisReflection.onePointCongr (1 : ℂ) = ((-1 : ℂ) : ExtendedComplex) := by
    change ((-conj (1 : ℂ) : ℂ) : ExtendedComplex) = _
    simp
  have hG0 : planeAxisReflection.onePointCongr (0 : ℂ) = ((0 : ℂ) : ExtendedComplex) := by
    change ((-conj (0 : ℂ) : ℂ) : ExtendedComplex) = _
    simp
  have hGi : planeAxisReflection.onePointCongr ∞ = ∞ := rfl
  rw [hG1] at hα
  rw [hGi, hG0] at hβ
  exact ⟨{
    model := N
    liftBase := a
    liftBase_proj := ha
    matrices := δ
    represents := hδ
    alphaAttract := (-1 : ℂ)
    betaAttract := ∞
    betaRepel := (0 : ℂ)
    alpha_attracting := hα
    beta_attracting_repelling := hβ
    frame := 1
    frame_beta_repel := by rw [map_one]; rfl
    frame_beta_attract := by rw [map_one]; rfl
    coordinate := -1
    frame_alpha_attract := by rw [map_one]; norm_num
    coordinate_ne_zero := by norm_num }, rfl, rfl, rfl, hN⟩

/-- The actual negative mirror frame rules out every positive normalized
model of that same ordered polygon on the conjugate original surface. -/
theorem NormalizedCanonicalFuchsianModel.mirror_not_available
    (P : NormalizedCanonicalFuchsianModel hg e (MarkedRiemannSurface.refl R)) :
    ¬ (∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := (originalMirrorNative R.toSourceClosedRS)) hg e m)) := by
  obtain ⟨F, hcoord, _hbase, _hmatrices, _hcover⟩ := P.exists_negative_mirror_endpointFrame
  intro h
  have hp := (F.availability_iff_positive (originalMirrorNative R.toSourceClosedRS) hg e).mp h
  rw [hcoord] at hp
  norm_num at hp

/-- On the same original carrier and with the same prescribed polygon,
at least one actual complex atlas (the given one or its literal conjugate)
fails the fixed positive ordered normalization. -/
theorem exists_closed_ordered_marking_without_normalized_models
    (R : ClosedRiemannSurface X) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g) :
    ∃ S : ClosedRiemannSurface X,
      ¬ (∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := S) hg e m)) := by
  classical
  by_cases h : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)
  · obtain ⟨P⟩ := h (MarkedRiemannSurface.refl R)
    exact ⟨originalMirrorNative R.toSourceClosedRS, P.mirror_not_available⟩
  · exact ⟨R, h⟩

/-- An actual closed reference with a genuinely negative endpoint coordinate
exists on this same carrier and with this exact prescribed polygon. The
whole geometric frame is produced, rather than postulated from a scalar. -/
theorem exists_negative_originalCanonicalEndpointFrame
    (R : ClosedRiemannSurface X) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g) :
    ∃ S : ClosedRiemannSurface X, ∃ F : OriginalCanonicalEndpointFrame S hg e,
      F.coordinate < 0 ∧ ¬ (∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := S) hg e m)) := by
  obtain ⟨S, hS⟩ := exists_closed_ordered_marking_without_normalized_models R hg e
  obtain ⟨F⟩ := nonempty_originalCanonicalEndpointFrame S hg e
  have hnot : ¬ 0 < F.coordinate := fun h => hS ((F.availability_iff_positive S hg e).mpr h)
  refine ⟨S, F, ?_, hS⟩
  rcases lt_or_eq_of_le (le_of_not_gt hnot) with hneg | hzero
  · exact hneg
  · exact False.elim (F.coordinate_ne_zero hzero)

end LowDimensionalTopology.Geometry.Teichmuller
