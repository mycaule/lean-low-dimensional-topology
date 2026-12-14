module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantFourGrouping
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInvariantSixDomainExchange
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The actual finite six-variable source cylinders

Positive invariant exclusions retain genuine absolute integrability while
moving the original coefficient fundamental region to the inserted point.
Only the two concrete six-coordinate maps needed by the literal C2 and C3
terms are used, followed by their actual four-variable grouping.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

open Surfaces LiZhongQC GammaMeasurableBeltrami

private instance sourceExchangeFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private abbrev SourceFour := (ℍ × ℍ) × (ℍ × ℍ)
private abbrev SourceSixCylinder := (ℍ × ℍ) × SourceFour
private abbrev SourceSixCycle := ℍ × (((ℍ × ℍ) × ℍ) × (ℍ × ℍ))
private def sourceFourArea : Measure SourceFour :=
  (flatArea.prod flatArea).prod (flatArea.prod flatArea)
private instance sourceFourArea_sigmaFinite : SigmaFinite sourceFourArea := by
  unfold sourceFourArea
  infer_instance

private def sourceCylinderArea : Measure SourceSixCylinder :=
  (flatArea.prod flatArea).prod sourceFourArea
private def sourceCycleArea : Measure SourceSixCycle :=
  flatArea.prod (((flatArea.prod flatArea).prod flatArea).prod (flatArea.prod flatArea))

private def sourceSixMap2 : SourceSixCylinder ≃ᵐ SourceSixCycle :=
  (MeasurableEquiv.prodComm).trans
    ((((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl (ℍ × ℍ))).prodCongr
      (MeasurableEquiv.refl (ℍ × ℍ))).trans
    (((MeasurableEquiv.prodAssoc).prodCongr (MeasurableEquiv.refl (ℍ × ℍ))).trans
    ((MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl ℍ).prodCongr (MeasurableEquiv.prodAssoc.symm)).trans
    (((MeasurableEquiv.refl ℍ).prodCongr ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl ℍ))).trans
    (((MeasurableEquiv.refl ℍ).prodCongr ((MeasurableEquiv.prodAssoc.symm).prodCongr (MeasurableEquiv.refl ℍ))).trans
    (((MeasurableEquiv.refl ℍ).prodCongr ((MeasurableEquiv.prodAssoc.symm).prodCongr (MeasurableEquiv.refl ℍ))).trans
    (((MeasurableEquiv.refl ℍ).prodCongr (MeasurableEquiv.prodAssoc)).trans
    (((MeasurableEquiv.refl ℍ).prodCongr
      ((MeasurableEquiv.refl ((ℍ × ℍ) × ℍ)).prodCongr (MeasurableEquiv.prodComm))))))))))))

private theorem sourceSixMap2_apply (b : SourceSixCylinder) :
    sourceSixMap2 b = (b.2.1.2, (((b.1.1, b.2.1.1), b.2.2.1), (b.1.2, b.2.2.2))) := rfl

private theorem sourceSixMap2_measurePreserving :
    MeasurePreserving sourceSixMap2 sourceCylinderArea sourceCycleArea := by
  have h1 := Measure.measurePreserving_swap (μ := (flatArea.prod flatArea)) (ν := ((flatArea.prod flatArea).prod
    (flatArea.prod flatArea)))
  have h2 := ((Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea)).prod (MeasurePreserving.id
    (flatArea.prod flatArea))).prod (MeasurePreserving.id (flatArea.prod flatArea))
  have h3 := (measurePreserving_prodAssoc flatArea flatArea (flatArea.prod flatArea)).prod (MeasurePreserving.id
    (flatArea.prod flatArea))
  have h4 := measurePreserving_prodAssoc flatArea (flatArea.prod (flatArea.prod flatArea)) (flatArea.prod flatArea)
  have h5 := (MeasurePreserving.id flatArea).prod ((measurePreserving_prodAssoc (flatArea.prod (flatArea.prod
    flatArea)) flatArea flatArea).symm)
  have h6 := (MeasurePreserving.id flatArea).prod ((Measure.measurePreserving_swap (μ := (flatArea.prod
    (flatArea.prod flatArea))) (ν := flatArea)).prod (MeasurePreserving.id flatArea))
  have h7 := (MeasurePreserving.id flatArea).prod (((measurePreserving_prodAssoc flatArea flatArea (flatArea.prod
    flatArea)).symm).prod (MeasurePreserving.id flatArea))
  have h8 := (MeasurePreserving.id flatArea).prod (((measurePreserving_prodAssoc (flatArea.prod flatArea) flatArea
    flatArea).symm).prod (MeasurePreserving.id flatArea))
  have h9 := (MeasurePreserving.id flatArea).prod (measurePreserving_prodAssoc ((flatArea.prod flatArea).prod
    flatArea) flatArea flatArea)
  have h10 := (MeasurePreserving.id flatArea).prod ((MeasurePreserving.id ((flatArea.prod flatArea).prod
    flatArea)).prod (Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea)))
  exact h10.comp (h9.comp (h8.comp (h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp (h1)))))))))

private def sourceSixMap3 : SourceSixCylinder ≃ᵐ SourceSixCycle :=
  ((MeasurableEquiv.refl (ℍ × ℍ)).prodCongr (MeasurableEquiv.prodComm)).trans
    ((MeasurableEquiv.prodAssoc.symm).trans
    ((MeasurableEquiv.prodAssoc.symm).trans
    ((MeasurableEquiv.prodComm).trans
    (((MeasurableEquiv.refl ℍ).prodCongr ((MeasurableEquiv.prodAssoc).prodCongr (MeasurableEquiv.refl ℍ))).trans
    (((MeasurableEquiv.refl ℍ).prodCongr
      (((MeasurableEquiv.refl ℍ).prodCongr (MeasurableEquiv.prodAssoc.symm)).prodCongr
        (MeasurableEquiv.refl ℍ))).trans
    (((MeasurableEquiv.refl ℍ).prodCongr
      (((MeasurableEquiv.refl ℍ).prodCongr (MeasurableEquiv.prodComm)).prodCongr
        (MeasurableEquiv.refl ℍ))).trans
    (((MeasurableEquiv.refl ℍ).prodCongr ((MeasurableEquiv.prodAssoc.symm).prodCongr (MeasurableEquiv.refl ℍ))).trans
    (((MeasurableEquiv.refl ℍ).prodCongr (MeasurableEquiv.prodAssoc)).trans
    (((MeasurableEquiv.refl ℍ).prodCongr (MeasurableEquiv.prodComm)))))))))))

private theorem sourceSixMap3_apply (b : SourceSixCylinder) :
    sourceSixMap3 b = (b.2.1.2, (((b.1.2, b.2.2.1), b.2.1.1), (b.1.1, b.2.2.2))) := rfl

private theorem sourceSixMap3_measurePreserving :
    MeasurePreserving sourceSixMap3 sourceCylinderArea sourceCycleArea := by
  have h1 := (MeasurePreserving.id (flatArea.prod flatArea)).prod (Measure.measurePreserving_swap (μ :=
    (flatArea.prod flatArea)) (ν := (flatArea.prod flatArea)))
  have h2 := (measurePreserving_prodAssoc (flatArea.prod flatArea) (flatArea.prod flatArea) (flatArea.prod
    flatArea)).symm
  have h3 := (measurePreserving_prodAssoc ((flatArea.prod flatArea).prod (flatArea.prod flatArea)) flatArea
    flatArea).symm
  have h4 := Measure.measurePreserving_swap (μ := (((flatArea.prod flatArea).prod (flatArea.prod flatArea)).prod
    flatArea)) (ν := flatArea)
  have h5 := (MeasurePreserving.id flatArea).prod ((measurePreserving_prodAssoc flatArea flatArea (flatArea.prod
    flatArea)).prod (MeasurePreserving.id flatArea))
  have h6 := (MeasurePreserving.id flatArea).prod (((MeasurePreserving.id flatArea).prod
    ((measurePreserving_prodAssoc flatArea flatArea flatArea).symm)).prod (MeasurePreserving.id flatArea))
  have h7 := (MeasurePreserving.id flatArea).prod (((MeasurePreserving.id flatArea).prod
    (Measure.measurePreserving_swap (μ := (flatArea.prod flatArea)) (ν := flatArea))).prod (MeasurePreserving.id
    flatArea))
  have h8 := (MeasurePreserving.id flatArea).prod (((measurePreserving_prodAssoc flatArea flatArea (flatArea.prod
    flatArea)).symm).prod (MeasurePreserving.id flatArea))
  have h9 := (MeasurePreserving.id flatArea).prod (measurePreserving_prodAssoc (flatArea.prod flatArea)
    (flatArea.prod flatArea) flatArea)
  have h10 := (MeasurePreserving.id flatArea).prod (Measure.measurePreserving_swap (μ := (flatArea.prod flatArea))
    (ν := ((flatArea.prod flatArea).prod flatArea)))
  exact h10.comp (h9.comp (h8.comp (h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp (h1)))))))))


private def sourceSixMap (reverse : Bool) : SourceSixCylinder ≃ᵐ SourceSixCycle :=
  if reverse then sourceSixMap3 else sourceSixMap2

private theorem sourceSixMap_measurePreserving (reverse : Bool) :
    MeasurePreserving (sourceSixMap reverse) sourceCylinderArea sourceCycleArea := by
  cases reverse with
  | false => exact sourceSixMap2_measurePreserving
  | true => exact sourceSixMap3_measurePreserving

private def sourceInsertedPoint (reverse : Bool) (a : SourceSixCycle) : ℍ :=
  if reverse then a.2.2.1 else a.2.1.1.1

private theorem sourceSixMap_original_preimage (reverse : Bool) (F : Set ℍ) :
    sourceSixMap reverse ⁻¹' {a : SourceSixCycle | a.1 ∈ F} =
      {b : SourceSixCylinder | b.2.1.2 ∈ F} := by
  cases reverse <;> rfl

private theorem sourceSixMap_inserted_preimage (reverse : Bool) (F : Set ℍ) :
    sourceSixMap reverse ⁻¹' {a : SourceSixCycle | sourceInsertedPoint reverse a ∈ F} =
      {b : SourceSixCylinder | b.1.1 ∈ F} := by
  cases reverse <;> rfl

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (p : ℍ → X) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

/-- The literal positive-cut C2/C3 density in coordinate order
((zeta,z),((eta,xi),(rho,sigma))). Its original restriction is xi in F. -/
def harmonicInvariantSixCylinder (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool)
    (b : (ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) : ℂ :=
  invariantSameHalfFourDensity reverse
    (NativeHarmonicBeltrami.coefficient R p u) (NativeHarmonicBeltrami.coefficient R p v)
    (NativeHarmonicBeltrami.coefficient R p w) (NativeHarmonicBeltrami.coefficient R p s)
    e t b.1.1 b.1.2 b.2

private def sourceCycleTerm (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) : SourceSixCycle → ℂ :=
  if reverse then harmonicInvariantThirdSix R p e t u v w s
  else harmonicInvariantSecondSix R p e t u v w s

private theorem sourceCycleTerm_pullback (e t : ℝ)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) :
    sourceCycleTerm R p e t u v w s reverse ∘ sourceSixMap reverse =
      harmonicInvariantSixCylinder R p e t u v w s reverse := by
  cases reverse <;> rfl

variable (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hF in
private theorem sourceCycleTerm_domain_exchange (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) :
    IntegrableOn (sourceCycleTerm R p e t u v w s reverse)
        {a : SourceSixCycle | a.1 ∈ F} sourceCycleArea ∧
      IntegrableOn (sourceCycleTerm R p e t u v w s reverse)
        {a : SourceSixCycle | sourceInsertedPoint reverse a ∈ F} sourceCycleArea ∧
      (∫ a in {a : SourceSixCycle | a.1 ∈ F}, sourceCycleTerm R p e t u v w s reverse a
        ∂sourceCycleArea) =
      ∫ a in {a : SourceSixCycle | sourceInsertedPoint reverse a ∈ F},
        sourceCycleTerm R p e t u v w s reverse a ∂sourceCycleArea := by
  cases reverse with
  | false => exact harmonicInvariantSecondSix_domain_exchange R p hp P F hF e t he ht u v w s
  | true => exact harmonicInvariantThirdSix_domain_exchange R p hp P F hF e t he ht u v w s

include hp hF in
/-- The original coefficient cylinder xi in F and the inserted cylinder
zeta in F carry equal genuine positive-cut integrals of the same six-variable
density. Both integrals are absolute, for the same given F. -/
theorem harmonicInvariantSixCylinder_domain_exchange
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) :
    IntegrableOn (harmonicInvariantSixCylinder R p e t u v w s reverse)
        {b : ((ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) | b.2.1.2 ∈ F}
        ((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea))) ∧
      IntegrableOn (harmonicInvariantSixCylinder R p e t u v w s reverse)
        {b : ((ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) | b.1.1 ∈ F}
        ((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea))) ∧
      (∫ b in {b : ((ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) | b.2.1.2 ∈ F},
        harmonicInvariantSixCylinder R p e t u v w s reverse b
          ∂((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea)))) =
      ∫ b in {b : ((ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) | b.1.1 ∈ F},
        harmonicInvariantSixCylinder R p e t u v w s reverse b
          ∂((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea))) := by
  have hs := sourceCycleTerm_domain_exchange R p hp P F hF e t he ht u v w s reverse
  let T := sourceSixMap reverse
  have hmp := sourceSixMap_measurePreserving reverse
  have hfun := sourceCycleTerm_pullback R p e t u v w s reverse
  have h0 := (hmp.integrableOn_comp_preimage T.measurableEmbedding).mpr hs.1
  rw [sourceSixMap_original_preimage, hfun] at h0
  have h1 := (hmp.integrableOn_comp_preimage T.measurableEmbedding).mpr hs.2.1
  rw [sourceSixMap_inserted_preimage, hfun] at h1
  have hi0 := hmp.setIntegral_preimage_emb T.measurableEmbedding
    (sourceCycleTerm R p e t u v w s reverse) {a : SourceSixCycle | a.1 ∈ F}
  have hi1 := hmp.setIntegral_preimage_emb T.measurableEmbedding
    (sourceCycleTerm R p e t u v w s reverse)
    {a : SourceSixCycle | sourceInsertedPoint reverse a ∈ F}
  change (∫ b in sourceSixMap reverse ⁻¹' {a : SourceSixCycle | a.1 ∈ F},
    (sourceCycleTerm R p e t u v w s reverse ∘ sourceSixMap reverse) b ∂sourceCylinderArea) = _ at hi0
  change (∫ b in sourceSixMap reverse ⁻¹'
      {a : SourceSixCycle | sourceInsertedPoint reverse a ∈ F},
    (sourceCycleTerm R p e t u v w s reverse ∘ sourceSixMap reverse) b ∂sourceCylinderArea) = _ at hi1
  rw [sourceSixMap_original_preimage, hfun] at hi0
  rw [sourceSixMap_inserted_preimage, hfun] at hi1
  exact ⟨h0, h1, hi0.trans (hs.2.2.trans hi1.symm)⟩

include hp hF in
/-- Integrating the true four coefficient variables after the same finite
domain transfer gives the two original cut A pairings. The lower C3 factor
retains its reversed points. No principal-value limit is moved in this step. -/
theorem harmonicInvariantSixCylinder_integral_eq_cut_product
    (e t : ℝ) (he : 0 < e) (ht : 0 < t)
    (u v w s : HolomorphicQuadraticDifferential R.toRiemannAtlas) (reverse : Bool) :
    let μ := NativeHarmonicBeltrami.coefficient R p u
    let ν := NativeHarmonicBeltrami.coefficient R p v
    let χ := NativeHarmonicBeltrami.coefficient R p w
    let ψ := NativeHarmonicBeltrami.coefficient R p s
    let product : ℍ × ℍ → ℂ := fun q => invariantBilinear μ χ e q.1 q.2 *
      conj (invariantBilinear ν ψ t (if reverse then q.2 else q.1) (if reverse then q.1 else q.2))
    Integrable product ((flatArea.restrict F).prod flatArea) ∧
      (∫ b in {b : ((ℍ × ℍ) × ((ℍ × ℍ) × (ℍ × ℍ))) | b.2.1.2 ∈ F},
        harmonicInvariantSixCylinder R p e t u v w s reverse b
          ∂((flatArea.prod flatArea).prod ((flatArea.prod flatArea).prod (flatArea.prod flatArea)))) =
      ∫ ζ in F, ∫ z : ℍ, product (ζ, z) ∂flatArea ∂flatArea := by
  let f := harmonicInvariantSixCylinder R p e t u v w s reverse
  let product : ℍ × ℍ → ℂ := fun q =>
    invariantBilinear (NativeHarmonicBeltrami.coefficient R p u)
      (NativeHarmonicBeltrami.coefficient R p w) e q.1 q.2 *
    conj (invariantBilinear (NativeHarmonicBeltrami.coefficient R p v)
      (NativeHarmonicBeltrami.coefficient R p s) t
      (if reverse then q.2 else q.1) (if reverse then q.1 else q.2))
  have hd := harmonicInvariantSixCylinder_domain_exchange R p hp P F hF e t he ht u v w s reverse
  have hmeasure : sourceCylinderArea.restrict {b : SourceSixCylinder | b.1.1 ∈ F} =
      (((flatArea.restrict F).prod flatArea).prod sourceFourArea) := by
    have hset : {b : SourceSixCylinder | b.1.1 ∈ F} =
        (F ×ˢ (univ : Set ℍ)) ×ˢ (univ : Set SourceFour) := by
      ext b
      simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true]
    change ((flatArea.prod flatArea).prod sourceFourArea).restrict _ = _
    rw [hset, ← Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hjoint : Integrable f (((flatArea.restrict F).prod flatArea).prod sourceFourArea) := by
    have hi := hd.2.1
    change Integrable f (sourceCylinderArea.restrict {b : SourceSixCylinder | b.1.1 ∈ F}) at hi
    rw [hmeasure] at hi
    exact hi
  have hg (q : ℍ × ℍ) : (∫ a : SourceFour, f (q, a) ∂sourceFourArea) = product q :=
    (invariantSameHalfFour_ofQuadratic_grouped R p hp u v w s e t he ht q.1 q.2 reverse).2
  have hprod : Integrable product ((flatArea.restrict F).prod flatArea) :=
    hjoint.integral_prod_left.congr (Eventually.of_forall hg)
  refine ⟨hprod, ?_⟩
  calc
    _ = ∫ b in {b : SourceSixCylinder | b.1.1 ∈ F}, f b ∂sourceCylinderArea := hd.2.2
    _ = ∫ b : SourceSixCylinder, f b
        ∂(((flatArea.restrict F).prod flatArea).prod sourceFourArea) := by
      rw [hmeasure]
    _ = ∫ q : ℍ × ℍ, ∫ a : SourceFour, f (q, a) ∂sourceFourArea
        ∂((flatArea.restrict F).prod flatArea) := integral_prod f hjoint
    _ = ∫ q : ℍ × ℍ, product q ∂((flatArea.restrict F).prod flatArea) :=
      integral_congr_ae (Eventually.of_forall hg)
    _ = _ := integral_prod product hprod

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
