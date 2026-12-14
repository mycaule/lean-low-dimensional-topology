module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceBersDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceGammaChange

/-!
# The existing reference derivative in the existing finite Bers chart

The two original weighted coordinate maps identify the derivative of the
actual group reference change with its already defined weighted Bers map.
The original chart inverse is used only near a point of its actual target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami BersWeighted NormalizedCoefficientTransport

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (R : ClosedRiemannSurface A) (R1 : ClosedRiemannSurface B)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hgenus1 : R1.HasGenus g)
    (e : A ≃ₜ B)
    (he : letI := R.toRiemannAtlas.toChartedSpace
      letI := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS e)
    {Γ Γ1 : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ)
    (hΓ1 : LiZhongQC.IsFuchsian Γ1) {p : ℍ → A} {p1 : ℍ → B}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hp1 : letI := R1.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ1 p1)
    (w : ℍ ≃ₜ ℍ) (hw : LiZhongQC.IsLift p p1 e w) (M : Deck)
    (hM : ∀ τ : ℍ, normalizedUpperEquiv (zeroCoefficient Γ) τ = M • w τ)

local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "hP" => canonicalHandleGroupPresentation g
local notation "GC" => gammaBersCoordinates R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
local notation "GC1" => gammaBersCoordinates R1 hg hgenus1 hΓ1
  (LiZhongQC.s27g_actsFreely hp1) hp1
local notation "W" => weightedLinearBersCoordinates R hg hgenus hP hΓ hp
local notation "W1" => weightedLinearBersCoordinates R1 hg hgenus1 hP hΓ1 hp1
local notation "Ref" => referenceGammaEquiv R R1 hg hgenus hgenus1 e he hΓ hΓ1 hp hp1

/-- The original group reference square retains the independently chosen weighted frames. -/
theorem referenceGammaEquiv_zero_bersCoordinates (a : LiZhongQC.TeichGamma Γ) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R1.toRiemannAtlas.toChartedSpace
    GC1 (Ref a) = W1
      (givenReferenceBersMap hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM ((W).symm (GC a))) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R1.toRiemannAtlas.isManifold
  let E := gammaEquiv R hg hgenus hP hΓ (LiZhongQC.s27g_actsFreely hp) hp
  let E1 := gammaEquiv R1 hg hgenus1 hP hΓ1 (LiZhongQC.s27g_actsFreely hp1) hp1
  let BC1 := bersCoordinates R1 hg hgenus1 hP hΓ1 (LiZhongQC.s27g_actsFreely hp1) hp1
  have h := referenceChangeEquiv_bersCoordinates R R1 hg hgenus hgenus1 e he
    hΓ hΓ1 hp hp1 w hw (zeroCoefficient Γ) M hM (E.symm a)
  change BC1 (E1.symm (E1
    (referenceChangeEquiv R R1 hg hgenus hgenus1 e he (E.symm a)))) = _
  rw [E1.symm_apply_apply]
  exact h

/-- The actual finite chart derivative is the actual weighted derivative in both original frames. -/
theorem referenceGammaEquiv_zero_finiteChart_hasFDerivAt (a : LiZhongQC.TeichGamma Γ) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R1.toRiemannAtlas.toChartedSpace
    letI := gammaQCMetricSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
    letI : Nonempty (LiZhongQC.TeichGamma Γ) := ⟨LiZhongQC.TeichGamma.origin Γ⟩
    let hGC := gammaBersCoordinates_isOpenEmbedding R hg hgenus hΓ
      (LiZhongQC.s27g_actsFreely hp) hp
    let e0 := hGC.toOpenPartialHomeomorph GC
    let G := givenReferenceBersMap hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
    HasFDerivAt (GC1 ∘ Ref ∘ e0.symm)
      (((W1).toContinuousLinearMap.comp (fderiv ℂ G ((W).symm (GC a)))).comp
        (W).symm.toContinuousLinearMap) (GC a) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R1.toRiemannAtlas.toChartedSpace
  let := gammaQCMetricSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
  let : Nonempty (LiZhongQC.TeichGamma Γ) := ⟨LiZhongQC.TeichGamma.origin Γ⟩
  let hGC := gammaBersCoordinates_isOpenEmbedding R hg hgenus hΓ
    (LiZhongQC.s27g_actsFreely hp) hp
  let e0 := hGC.toOpenPartialHomeomorph GC
  let G := givenReferenceBersMap hp hp1 hΓ e w hw (zeroCoefficient Γ) M hM
  let F : Z → Z := fun z => W1 (G ((W).symm z))
  have hmem : (W).symm (GC a) ∈ coefficientBersImage hΓ := by
    obtain ⟨μ, rfl⟩ := gammaCoefficientProjectionBall_surjective R hg hgenus hΓ
      (LiZhongQC.s27g_actsFreely hp) hp a
    change (W).symm
      (bersCoordinates R hg hgenus hP hΓ (LiZhongQC.s27g_actsFreely hp) hp
        (coefficientProjectionBall R hg hgenus hP hΓ
          (LiZhongQC.s27g_actsFreely hp) hp μ)) ∈ _
    rw [coefficientProjectionBall_coordinates, ContinuousLinearEquiv.symm_apply_apply]
    exact (mem_coefficientBersImage_iff_coefficient hΓ _).mpr ⟨μ, rfl⟩
  have hG : DifferentiableAt ℂ G ((W).symm (GC a)) :=
    ((givenReferenceBersMap_analytic_bothDirections R R1 hg hgenus hΓ hΓ1 hp hp1
      e w hw (zeroCoefficient Γ) M hM).1 _ hmem).differentiableAt
  have hF : HasFDerivAt F
      (((W1).toContinuousLinearMap.comp (fderiv ℂ G ((W).symm (GC a)))).comp
        (W).symm.toContinuousLinearMap) (GC a) :=
    ((W1).toContinuousLinearMap.hasFDerivAt.comp _ hG.hasFDerivAt).comp _
      (W).symm.toContinuousLinearMap.hasFDerivAt
  have hnear : (GC1 ∘ Ref ∘ e0.symm) =ᶠ[𝓝 (GC a)] F := by
    filter_upwards [hGC.isOpenMap.isOpen_range.mem_nhds (mem_range_self a)] with z hz
    obtain ⟨b, rfl⟩ := hz
    change GC1 (Ref (e0.symm (GC b))) = W1 (G ((W).symm (GC b)))
    rw [hGC.toOpenPartialHomeomorph_left_inv]
    exact referenceGammaEquiv_zero_bersCoordinates R R1 hg hgenus hgenus1 e he
      hΓ hΓ1 hp hp1 w hw M hM b
  exact hF.congr_of_eventuallyEq hnear

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
