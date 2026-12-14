module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortGeodesicCriticalModel

/-!
# The two initial side elements are simple in the original torus group

The existing ideal quadrilateral is transported through the already proved
equivalence of its native and original actions. Two explicit points on each
paired side identify both initial matrices as side elements of that actual
convex fundamental polygon.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Pointwise MatrixGroups

namespace LowDimensionalTopology.Geometry.Fuchsian

open Hyperbolic Mobius Surfaces DiscreteGroups DiscreteGroups.Action
open DiscreteGroups.Action.Actions

theorem torusInitialQuad_original_fundamental :
    letI := torusExampleData.nativeAction
    IsFundamentalDomain torusExampleGroup ℍ MeasureTheory.volume torusInitialQuad := by
  let := torusExampleData.nativeAction
  have he (g : torusExampleGroup) (z : ℍ) :
      (Homeomorph.refl ℍ) (g • z) =
        torusNativeOriginalEquiv.symm g • (Homeomorph.refl ℍ) z := by
    change g • z = (torusNativeOriginalEquiv.symm g).val z
    have h := torusNativeOriginalEquiv_action (torusNativeOriginalEquiv.symm g) z
    rwa [torusNativeOriginalEquiv.apply_symm_apply] at h
  simpa using IsFundamentalDomain.equivariant_preimage torusNativeOriginalEquiv.symm
    (Homeomorph.refl ℍ) he torusInitialQuad_fundamental

theorem torusInitialQuad_original_compact_tiles :
    letI := torusExampleData.nativeAction
    ∀ K : Set ℍ, IsCompact K →
      {g : torusExampleGroup | (g • closure torusInitialQuad ∩ K).Nonempty}.Finite := by
  let := torusExampleData.nativeAction
  intro K hK
  have hf := (torusInitialQuad_closed_tiles_locallyFinite.finite_nonempty_inter_compact hK).image
    torusNativeOriginalEquiv
  apply hf.subset
  rintro g ⟨x, ⟨z, hz, rfl⟩, hxK⟩
  refine ⟨torusNativeOriginalEquiv.symm g, ⟨g • z, ⟨z, hz, ?_⟩, hxK⟩,
    torusNativeOriginalEquiv.apply_symm_apply g⟩
  have he := torusNativeOriginalEquiv_action (torusNativeOriginalEquiv.symm g) z
  rw [torusNativeOriginalEquiv.apply_symm_apply] at he
  exact he.symm

theorem torusInitialQuad_original_polygon :
    IsConvexFuchsianPolygon torusExampleData.cayleyData
      (torusExampleData.cayleyCoordinate '' torusInitialQuad) :=
  torusExampleData.cayley_polygon torusInitialQuad_original_fundamental
    torusInitialQuad_hConvex torusInitialQuad_original_compact_tiles

/-- Two actual paired-side points certify a nontrivial closed-tile
intersection for each of the original two generators. -/
theorem torusPair_nontrivial_closed_intersection (b : Bool) :
    (closure torusInitialQuad ∩
      (hSLIsometry (torusPairSL b)) '' closure torusInitialQuad).Nontrivial := by
  have hclosed (a b : ℝ) (hb : 0 < b)
      (h₁ : 0 ≤ a ^ 2 + b ^ 2 + a) (h₂ : a ≤ 1)
      (h₃ : 0 ≤ a ^ 2 + b ^ 2 - a) (h₄ : -1 ≤ a) :
      metricProbe a b hb ∈ closure torusInitialQuad := by
    rw [torusInitialQuad_closure]
    change 0 ≤ torusCircleQ (-1) 0 (metricProbe a b hb) ∧
      (metricProbe a b hb).re ≤ 1 ∧
      0 ≤ torusCircleQ 0 1 (metricProbe a b hb) ∧
      -1 ≤ (metricProbe a b hb).re
    refine ⟨?_, h₂, ?_, h₄⟩
    · simpa [torusCircleQ, metricProbe, Complex.normSq_apply, pow_two] using h₁
    · simpa [torusCircleQ, metricProbe, Complex.normSq_apply, pow_two] using h₃
  cases b
  · change (closure torusInitialQuad ∩
        (hSLIsometry torusExampleFSL) '' closure torusInitialQuad).Nontrivial
    refine ⟨metricProbe 1 1 (by norm_num), ⟨hclosed 1 1 _ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩,
      metricProbe 1 2 (by norm_num), ⟨hclosed 1 2 _ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩, ?_⟩
    · refine ⟨metricProbe (-1 / 5) (2 / 5) (by norm_num),
        hclosed _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      apply UpperHalfPlane.ext
      change ((torusExampleFSL • metricProbe (-1 / 5) (2 / 5) _ : ℍ) : ℂ) = _
      rw [torusExampleFSL_coe]
      norm_num [metricProbe, Complex.ext_iff, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
    · refine ⟨metricProbe (-1 / 2) (1 / 2) (by norm_num),
        hclosed _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      apply UpperHalfPlane.ext
      change ((torusExampleFSL • metricProbe (-1 / 2) (1 / 2) _ : ℍ) : ℂ) = _
      rw [torusExampleFSL_coe]
      norm_num [metricProbe, Complex.ext_iff, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
    · intro he
      have hh := congrArg UpperHalfPlane.im he
      norm_num [metricProbe] at hh
  · change (closure torusInitialQuad ∩
        (hSLIsometry torusExampleGSL) '' closure torusInitialQuad).Nontrivial
    refine ⟨metricProbe (-1) 1 (by norm_num), ⟨hclosed (-1) 1 _ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩,
      metricProbe (-1) 2 (by norm_num), ⟨hclosed (-1) 2 _ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩, ?_⟩
    · refine ⟨metricProbe (1 / 5) (2 / 5) (by norm_num),
        hclosed _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      apply UpperHalfPlane.ext
      change ((torusExampleGSL • metricProbe (1 / 5) (2 / 5) _ : ℍ) : ℂ) = _
      rw [torusExampleGSL_coe]
      norm_num [metricProbe, Complex.ext_iff, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
    · refine ⟨metricProbe (1 / 2) (1 / 2) (by norm_num),
        hclosed _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      apply UpperHalfPlane.ext
      change ((torusExampleGSL • metricProbe (1 / 2) (1 / 2) _ : ℍ) : ℂ) = _
      rw [torusExampleGSL_coe]
      norm_num [metricProbe, Complex.ext_iff, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
    · intro he
      have hh := congrArg UpperHalfPlane.im he
      norm_num [metricProbe] at hh

/-- Both initial generators are simple in the whole original group. -/
theorem torusPair_isSimple (b : Bool) :
    IsSimple torusExampleGroup (realSLMobius (torusPairSL b)) := by
  let := torusExampleData.nativeAction
  let g : torusExampleGroup := torusExamplePairElement b
  have hg : g ≠ 1 := by
    intro h
    exact (torusPairSL_hyperbolic b).1.1 (congrArg Subtype.val h)
  have hn : (closure torusInitialQuad ∩ g • closure torusInitialQuad).Nontrivial := by
    have he : g • closure torusInitialQuad =
        (hSLIsometry (torusPairSL b)) '' closure torusInitialQuad := by
      apply image_congr
      intro z _
      exact torusExampleData.nativeAction_realSL g (torusPairSL b) rfl z
    rw [he]
    exact torusPair_nontrivial_closed_intersection b
  let hPoly := torusInitialQuad_original_polygon
  let e := subgroupConjugateEquivalence cayleyMobius torusExampleGroup
  have heg : e g ≠ 1 := fun h => hg (e.injective (h.trans (map_one e).symm))
  have hn' := torusExampleData.cayley_intersection_nontrivial torusInitialQuad g hn
  let s : FuchsianPolygonSides torusExampleData.cayleyData
      (torusExampleData.cayleyCoordinate '' torusInitialQuad) :=
    ⟨_, hPoly.side_of_nontrivial_intersection heg hn'⟩
  have hs : fuchsianSideElement hPoly s = e g :=
    ((hPoly.existsUnique_side_element s.property).choose_spec.2 (e g) ⟨heg, rfl⟩).symm
  have hh : MobiusHyperbolic (fuchsianSideElement hPoly s).val := by
    rw [hs]
    exact mobiusHyperbolic_conjugation_forward _ cayleyMobius (torusPairSL_hyperbolic b)
  have hsimple := hPoly.hyperbolic_side_isSimple s hh
  rw [hs] at hsimple
  exact (isSimple_conjugation torusExampleGroup (realSLMobius (torusPairSL b))
    cayleyMobius).mp hsimple

end LowDimensionalTopology.Geometry.Fuchsian
