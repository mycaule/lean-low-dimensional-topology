module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCrossRawB
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicMixedKernelSource
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareBounds
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernelAE

/-!
# The actual ordinary first mixed term in its original coefficient pairing

The original first term is an ordinary cross kernel times the actual mixed
source kernel. Its conjugated coefficient pairing has a genuine integrable
inner integral and groups, with positive squared-pi normalization, on the
same given fundamental region.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

open Surfaces LiZhongQC GammaMeasurableBeltrami WeilPetersson
open WeilPetersson.SourceKernel

private instance mixedFirstFlat_sigmaFinite : SigmaFinite flatArea := by
  apply SigmaFinite.of_map flatArea UpperHalfPlane.measurableEmbedding_coe.measurable.aemeasurable
  rw [map_flat_coe]
  infer_instance

private theorem mixedFirst_square_swap (a b : ℂ) : cauchySquare a b = cauchySquare b a := by
  unfold cauchySquare
  congr 1
  ring

private theorem mixedFirst_square_conj (a b : ℂ) :
    conj (cauchySquare a b) = cauchySquare (conj a) (conj b) := by
  simp only [cauchySquare, map_div₀, map_one, map_pow, map_sub]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (p : ℍ → X) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

/-- The ordinary first term of the actual mixed square-kernel derivative,
with the same original two coefficient evaluation points. -/
def canonicalMixedFirstKernelTerm
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ η : ℍ) : ℂ :=
  cauchySquare ξ (conj (η : ℂ)) * ∫ ρ : ℍ,
    harmonicPlane R p φ ρ * cauchySquare ρ (conj (η : ℂ)) *
      (∫ σ : ℍ, conj (harmonicPlane R p φ σ) *
        cauchySquare (conj (σ : ℂ)) ξ * cauchySquare (conj (σ : ℂ)) ρ ∂flatArea) ∂flatArea

/-- The first term agrees with the literal ordinary nested integral in
the actual three-term kernel definition. -/
theorem canonicalMixedFirstKernelTerm_eq_ordinary_integral
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ η : ℍ) :
    canonicalMixedFirstKernelTerm R p φ ξ η =
      (1 / ((ξ : ℂ) - conj (η : ℂ)) ^ 2) *
        ∫ ρ : ℍ, harmonicPlane R p φ ρ / ((ρ : ℂ) - conj (η : ℂ)) ^ 2 *
          (∫ σ : ℍ, conj (harmonicPlane R p φ σ) /
            ((conj (σ : ℂ) - ξ) ^ 2 * (conj (σ : ℂ) - ρ) ^ 2) ∂flatArea) ∂flatArea := by
  unfold canonicalMixedFirstKernelTerm cauchySquare
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ρ => by
    dsimp only
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun σ => by ring

include hp in
/-- Ordinary Fubini identifies the first term with the same actual mixed
source kernel, without changing either evaluation point. -/
theorem canonicalMixedFirstKernelTerm_eq_source
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ η : ℍ) :
    canonicalMixedFirstKernelTerm R p φ ξ η =
      cauchySquare ξ (conj (η : ℂ)) *
        sesquilinear (NativeHarmonicBeltrami.coefficient R p φ)
          (NativeHarmonicBeltrami.coefficient R p φ) ξ η := by
  have hj := harmonicMixed_joint_integrable R p hp φ φ ξ η
  have hs := integral_integral_swap
    (f := fun σ ρ : ℍ => sesquilinearIntegrand
      (NativeHarmonicBeltrami.coefficient R p φ)
      (NativeHarmonicBeltrami.coefficient R p φ) ξ η σ ρ) hj
  unfold canonicalMixedFirstKernelTerm sesquilinear
  rw [hs]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ρ => by
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun σ => by
      simp only [sesquilinearIntegrand, harmonicPlane_eq_coefficient]
      ring

private theorem canonicalMixedFirstKernelTerm_conj_expansion
    (φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ η : ℍ) :
    conj (canonicalMixedFirstKernelTerm R p φ ξ η) =
      cauchySquare η (conj (ξ : ℂ)) * ∫ σ : ℍ,
        conj (harmonicPlane R p φ σ) * cauchySquare (conj (σ : ℂ)) η *
          (∫ ρ : ℍ, harmonicPlane R p φ ρ * cauchySquare ρ (conj (ξ : ℂ)) *
            cauchySquare (conj (σ : ℂ)) ρ ∂flatArea) ∂flatArea := by
  simp only [canonicalMixedFirstKernelTerm, map_mul, ← integral_conj,
    mixedFirst_square_conj, Complex.conj_conj]
  rw [mixedFirst_square_swap (conj (ξ : ℂ)) (η : ℂ)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by
    dsimp only
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun ρ => by
      dsimp only
      rw [mixedFirst_square_swap (ρ : ℂ) (conj (σ : ℂ))]

include hp in
/-- The actual first mixed term has a genuine ordinary inner integral at
every original outer point, before multiplication by the other test slot. -/
theorem canonicalMixedFirstKernelTerm_inner_integrable
    (u φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (ξ : ℍ) :
    Integrable (fun η : ℍ => harmonicPlane R p u η *
      conj (canonicalMixedFirstKernelTerm R p φ ξ η)) flatArea := by
  let b := NativeHarmonicBeltrami.ambient R p hp u
  let c := NativeHarmonicBeltrami.ambient R p hp φ
  have hb : (fun η : ℍ => b η) =ᵐ[flatArea] NativeHarmonicBeltrami.coefficient R p u :=
    ae_hyperbolic_iff.mp (NativeHarmonicBeltrami.ambient_coe_ae R p hp u)
  have hc : (fun η : ℍ => c η) =ᵐ[flatArea] NativeHarmonicBeltrami.coefficient R p φ :=
    ae_hyperbolic_iff.mp (NativeHarmonicBeltrami.ambient_coe_ae R p hp φ)
  have hrow : MemLp (sesquilinear (NativeHarmonicBeltrami.coefficient R p φ)
      (NativeHarmonicBeltrami.coefficient R p φ) ξ) 2 flatArea :=
    (memLp_congr_ae (Eventually.of_forall fun η =>
      sesquilinear_eq_of_aeEq hc hc ξ η)).mp (sesquilinear_row_memLp_two c c ξ)
  have hanchor := squareConj_memLp_two _ (squareAnchor_memLp_two ξ)
  have hweighted := (squareAmbient_mul_memLp_two b _ hanchor).1
  apply (hweighted.integrable_mul hrow.star).congr
  filter_upwards [hb] with η hη
  change (b η * conj (cauchySquare (conj (η : ℂ)) ξ)) *
      conj (sesquilinear (NativeHarmonicBeltrami.coefficient R p φ)
        (NativeHarmonicBeltrami.coefficient R p φ) ξ η) = _
  rw [canonicalMixedFirstKernelTerm_eq_source R p hp φ ξ η]
  simp only [map_mul, hη, harmonicPlane_eq_coefficient,
    mixedFirst_square_swap (ξ : ℂ) (conj (η : ℂ))]
  ring

private abbrev MixedFirstFour := (ℍ × ℍ) × (ℍ × ℍ)
private def mixedFirstFourArea : Measure MixedFirstFour :=
  (flatArea.prod flatArea).prod (flatArea.prod flatArea)

include hp in
private theorem canonicalMixedFirstKernelTerm_raw_marginal
    (u v φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) (η ξ : ℍ) :
    Integrable (fun a : ℍ × ℍ => harmonicCrossRawBFour R p u v φ φ ((η, ξ), a))
        (flatArea.prod flatArea) ∧
      (∫ a : ℍ × ℍ, harmonicCrossRawBFour R p u v φ φ ((η, ξ), a)
        ∂(flatArea.prod flatArea)) =
      conj (harmonicPlane R p v ξ) *
        (harmonicPlane R p u η * conj (canonicalMixedFirstKernelTerm R p φ ξ η)) := by
  let μ := NativeHarmonicBeltrami.coefficient R p φ
  let C := NativeHarmonicBeltrami.coefficient R p u η *
    conj (NativeHarmonicBeltrami.coefficient R p v ξ) * cauchySquare η (conj (ξ : ℂ))
  let J : ℍ × ℍ → ℂ := fun a => sesquilinearIntegrand μ μ η ξ a.1 a.2
  let G : ℍ × ℍ → ℂ := fun a => harmonicCrossRawBFour R p u v φ φ ((η, ξ), a)
  have hj : Integrable J (flatArea.prod flatArea) :=
    harmonicMixed_joint_integrable R p hp φ φ η ξ
  have heq (a : ℍ × ℍ) : G a = C * J (Prod.swap a) := by
    dsimp only [G, C, J, μ, harmonicCrossRawBFour, sesquilinearIntegrand, Prod.swap]
    ring
  have hG : Integrable G (flatArea.prod flatArea) :=
    (((Measure.measurePreserving_swap (μ := flatArea) (ν := flatArea)).integrable_comp_of_integrable
      hj).const_mul C).congr (Eventually.of_forall fun a => (heq a).symm)
  refine ⟨hG, ?_⟩
  calc
    _ = ∫ σ : ℍ, ∫ ρ : ℍ, G (ρ, σ) ∂flatArea ∂flatArea := integral_prod_symm G hG
    _ = C * ∫ σ : ℍ, conj (harmonicPlane R p φ σ) * cauchySquare (conj (σ : ℂ)) η *
        (∫ ρ : ℍ, harmonicPlane R p φ ρ * cauchySquare ρ (conj (ξ : ℂ)) *
          cauchySquare (conj (σ : ℂ)) ρ ∂flatArea) ∂flatArea := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun σ => by
        dsimp only
        rw [← mul_assoc, ← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun ρ => by
          simp only [G, C, harmonicCrossRawBFour, harmonicPlane_eq_coefficient]
          ring
    _ = _ := by
      rw [canonicalMixedFirstKernelTerm_conj_expansion]
      simp only [C, harmonicPlane_eq_coefficient]
      ring

variable (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hF in
/-- The actual conjugated first term has absolute coefficient-pair and
outer integrals on the original `xi ∈ F` cylinder. Its ordinary grouping
gives exactly positive pi squared times the same paired integral as the
first mixed source-kernel product. -/
theorem canonicalMixedFirstKernelTerm_original_pairing_grouped
    (u v φ : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    let T : ℍ × ℍ → ℂ := fun a => conj (harmonicPlane R p v a.1) *
      (harmonicPlane R p u a.2 * conj (canonicalMixedFirstKernelTerm R p φ a.1 a.2))
    let product : ℍ × ℍ → ℂ := fun q =>
      sesquilinear (NativeHarmonicBeltrami.coefficient R p u)
        (NativeHarmonicBeltrami.coefficient R p v) q.1 q.2 *
      conj (sesquilinear (NativeHarmonicBeltrami.coefficient R p φ)
        (NativeHarmonicBeltrami.coefficient R p φ) q.1 q.2)
    (∀ ξ : ℍ, Integrable (fun η : ℍ => harmonicPlane R p u η *
      conj (canonicalMixedFirstKernelTerm R p φ ξ η)) flatArea) ∧
      Integrable T ((flatArea.restrict F).prod flatArea) ∧
      IntegrableOn (fun ξ : ℍ => conj (harmonicPlane R p v ξ) *
        ∫ η : ℍ, harmonicPlane R p u η *
          conj (canonicalMixedFirstKernelTerm R p φ ξ η) ∂flatArea) F flatArea ∧
      Integrable product ((flatArea.restrict F).prod flatArea) ∧
      (Real.pi : ℂ) ^ 2 *
        (∫ ξ in F, conj (harmonicPlane R p v ξ) *
          (∫ η : ℍ, harmonicPlane R p u η *
            conj (canonicalMixedFirstKernelTerm R p φ ξ η) ∂flatArea) ∂flatArea) =
        ∫ ζ in F, ∫ z : ℍ, product (ζ, z) ∂flatArea ∂flatArea := by
  dsimp only
  let raw := harmonicCrossRawBFour R p u v φ φ
  let S : Set MixedFirstFour := {a | a.1.2 ∈ F}
  let T : ℍ × ℍ → ℂ := fun a => conj (harmonicPlane R p v a.1) *
    (harmonicPlane R p u a.2 * conj (canonicalMixedFirstKernelTerm R p φ a.1 a.2))
  let M : ℍ × ℍ → ℂ := fun a => ∫ b : ℍ × ℍ, raw (a, b) ∂(flatArea.prod flatArea)
  have hgroup := harmonicCrossRawBFour_integral_eq_source_product R p hp P F hF u v φ φ
  have hmeasure : mixedFirstFourArea.restrict S =
      (flatArea.prod (flatArea.restrict F)).prod (flatArea.prod flatArea) := by
    have hset : S = ((univ : Set ℍ) ×ˢ F) ×ˢ (univ : Set (ℍ × ℍ)) := by
      ext a
      simp only [S, mem_ofPred_eq, mem_prod, mem_univ, true_and, and_true]
    unfold mixedFirstFourArea
    rw [hset, ← Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hraw : Integrable raw
      ((flatArea.prod (flatArea.restrict F)).prod (flatArea.prod flatArea)) := by
    have hi := hgroup.1
    change Integrable raw (mixedFirstFourArea.restrict S) at hi
    rw [hmeasure] at hi
    exact hi
  have hM : Integrable M (flatArea.prod (flatArea.restrict F)) := hraw.integral_prod_left
  have hpoint (a : ℍ × ℍ) : M a = T (Prod.swap a) :=
    (canonicalMixedFirstKernelTerm_raw_marginal R p hp u v φ a.1 a.2).2
  have hswap := Measure.measurePreserving_swap (μ := flatArea.restrict F) (ν := flatArea)
  have hT : Integrable T ((flatArea.restrict F).prod flatArea) :=
    (hswap.integrable_comp_of_integrable hM).congr (Eventually.of_forall fun a => by
      simpa only [Function.comp_apply, Prod.swap_swap] using hpoint (Prod.swap a))
  have houterEq (ξ : ℍ) : (∫ η : ℍ, T (ξ, η) ∂flatArea) =
      conj (harmonicPlane R p v ξ) *
        ∫ η : ℍ, harmonicPlane R p u η *
          conj (canonicalMixedFirstKernelTerm R p φ ξ η) ∂flatArea := by
    change (∫ η : ℍ, conj (harmonicPlane R p v ξ) *
      (harmonicPlane R p u η * conj (canonicalMixedFirstKernelTerm R p φ ξ η)) ∂flatArea) = _
    exact integral_const_mul _ _
  have houter : IntegrableOn (fun ξ : ℍ => conj (harmonicPlane R p v ξ) *
      ∫ η : ℍ, harmonicPlane R p u η *
        conj (canonicalMixedFirstKernelTerm R p φ ξ η) ∂flatArea) F flatArea :=
    hT.integral_prod_left.congr (Eventually.of_forall houterEq)
  have hrawValue : (∫ a in S, raw a ∂mixedFirstFourArea) =
      ∫ ξ in F, conj (harmonicPlane R p v ξ) *
        (∫ η : ℍ, harmonicPlane R p u η *
          conj (canonicalMixedFirstKernelTerm R p φ ξ η) ∂flatArea) ∂flatArea := by
    calc
      _ = ∫ a : MixedFirstFour, raw a
          ∂((flatArea.prod (flatArea.restrict F)).prod (flatArea.prod flatArea)) := by rw [hmeasure]
      _ = ∫ a : ℍ × ℍ, M a ∂(flatArea.prod (flatArea.restrict F)) := integral_prod raw hraw
      _ = ∫ a : ℍ × ℍ, M (Prod.swap a) ∂((flatArea.restrict F).prod flatArea) :=
        (hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding M).symm
      _ = ∫ a : ℍ × ℍ, T a ∂((flatArea.restrict F).prod flatArea) :=
        integral_congr_ae (Eventually.of_forall fun a => by
          simpa only [Prod.swap_swap] using hpoint (Prod.swap a))
      _ = ∫ ξ in F, ∫ η : ℍ, T (ξ, η) ∂flatArea ∂flatArea := integral_prod T hT
      _ = _ := integral_congr_ae (Eventually.of_forall houterEq)
  refine ⟨canonicalMixedFirstKernelTerm_inner_integrable R p hp u φ, hT, houter, hgroup.2.1, ?_⟩
  calc
    _ = (Real.pi : ℂ) ^ 2 * (∫ a in S, raw a ∂mixedFirstFourArea) :=
      congrArg (fun z : ℂ => (Real.pi : ℂ) ^ 2 * z) hrawValue.symm
    _ = _ := hgroup.2.2

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
