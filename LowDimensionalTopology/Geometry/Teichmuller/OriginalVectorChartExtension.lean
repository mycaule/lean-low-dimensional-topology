module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorPlaneVariation
public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup
public import LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality

/-!
# Compactly supported diffeomorphisms in an original chart

A plane diffeomorphism fixed outside a compact subset of an actual chart
target extends by the identity on the original surface. Compact support
gives smoothness across the chart boundary, and positivity of the plane
Jacobian gives positivity in every original pair of charts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

open scoped Classical in
/-- Conjugation inside the given chart, with the identity outside it. -/
def extendInChart (e : OpenPartialHomeomorph X ℂ) (F : ℂ → ℂ) (x : X) : X :=
  if x ∈ e.source then e.symm (F (e x)) else x

theorem extendInChart_eq (e : OpenPartialHomeomorph X ℂ) (F : ℂ → ℂ)
    {x : X} (hx : x ∈ e.source) :
    extendInChart e F x = e.symm (F (e x)) := by
  classical
  simp only [extendInChart, ite_eq_left hx]

theorem extendInChart_eq_self (e : OpenPartialHomeomorph X ℂ) (F : ℂ → ℂ)
    {K : Set ℂ} (hF : ∀ z, z ∉ K → F z = z) {x : X}
    (hx : x ∉ e.symm '' K) : extendInChart e F x = x := by
  classical
  by_cases hxs : x ∈ e.source
  · have hK : e x ∉ K := by
      intro hk
      exact hx ⟨e x, hk, e.left_inv hxs⟩
    rw [extendInChart_eq e F hxs, hF _ hK, e.left_inv hxs]
  · simp only [extendInChart, ite_eq_right hxs]

theorem plane_mapsTo_of_fixed_compl (F : ℂ ≃ₘ[ℝ] ℂ) {K U : Set ℂ}
    (hKU : K ⊆ U) (hF : ∀ z, z ∉ K → F z = z) : MapsTo F U U := by
  intro z hz
  by_contra hn
  have hK : F z ∉ K := fun hk => hn (hKU hk)
  have heq : F z = z := F.injective (hF (F z) hK)
  exact hn (heq.symm ▸ hz)

theorem plane_symm_fixed_compl (F : ℂ ≃ₘ[ℝ] ℂ) {K : Set ℂ}
    (hF : ∀ z, z ∉ K → F z = z) : ∀ z, z ∉ K → F.symm z = z := by
  intro z hz
  calc
    F.symm z = F.symm (F z) := congrArg F.symm (hF z hz).symm
    _ = z := F.symm_apply_apply z

/-- The inverse plane map gives a left inverse of the chart extension. -/
theorem extendInChart_leftInverse (e : OpenPartialHomeomorph X ℂ)
    (F : ℂ ≃ₘ[ℝ] ℂ) (hF : MapsTo F e.target e.target) :
    Function.LeftInverse (extendInChart e F.symm) (extendInChart e F) := by
  classical
  intro x
  by_cases hx : x ∈ e.source
  · have ht := hF (e.map_source hx)
    rw [extendInChart_eq e F hx,
      extendInChart_eq e F.symm (e.map_target ht), e.right_inv ht,
      F.symm_apply_apply, e.left_inv hx]
  · simp only [extendInChart, ite_eq_right hx]

/-- The compactly supported extension is smooth on the unchanged surface. -/
theorem extendInChart_contMDiff (R : RiemannSurface X) (e : OriginalComplexChart R)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.val.target)
    (F : ℂ ≃ₘ[ℝ] ℂ) (hF : ∀ z, z ∉ K → F z = z) :
    let := R.toRiemannAtlas.toChartedSpace
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extendInChart e.val F) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let := R.t2Space
  dsimp only
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  have hC : IsCompact (e.val.symm '' K) :=
    hK.image_of_continuousOn (e.val.continuousOn_symm.mono hKt)
  intro x
  by_cases hx : x ∈ e.val.source
  · have ht := plane_mapsTo_of_fixed_compl F hKt hF (e.val.map_source hx)
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas he ht).comp x
      (F.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas he hx))
    apply hs.congr_of_eventuallyEq
    filter_upwards [e.val.open_source.mem_nhds hx] with y hy
    exact extendInChart_eq e.val F hy
  · have hxC : x ∉ e.val.symm '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hx (e.val.map_target (hKt hz))
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
    exact extendInChart_eq_self e.val F hF hy

/-- The actual smooth equivalence obtained by extending through one chart. -/
def chartExtensionDiffeomorph (R : RiemannSurface X) (e : OriginalComplexChart R)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.val.target)
    (F : ℂ ≃ₘ[ℝ] ℂ) (hF : ∀ z, z ∉ K → F z = z) : SmoothSurfaceEquiv R R := by
  let := R.toRiemannAtlas.toChartedSpace
  have hFs := plane_symm_fixed_compl F hF
  exact
    { toEquiv :=
        { toFun := extendInChart e.val F
          invFun := extendInChart e.val F.symm
          left_inv := extendInChart_leftInverse e.val F
            (plane_mapsTo_of_fixed_compl F hKt hF)
          right_inv := extendInChart_leftInverse e.val F.symm
            (plane_mapsTo_of_fixed_compl F.symm hKt hFs) }
      contMDiff_toFun := extendInChart_contMDiff R e hK hKt F hF
      contMDiff_invFun := extendInChart_contMDiff R e hK hKt F.symm hFs }

@[simp]
theorem chartExtensionDiffeomorph_apply (R : RiemannSurface X)
    (e : OriginalComplexChart R) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.val.target) (F : ℂ ≃ₘ[ℝ] ℂ) (hF : ∀ z, z ∉ K → F z = z)
    (x : X) :
    (chartExtensionDiffeomorph R e hK hKt F hF).toHomeomorph x =
      extendInChart e.val F x := rfl

/-- Positivity holds in every original chart expression. -/
theorem extendInChart_preservesComplexOrientation (R : RiemannSurface X)
    (e : OriginalComplexChart R) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.val.target) (F : ℂ ≃ₘ[ℝ] ℂ) (hF : ∀ z, z ∉ K → F z = z)
    (hpos : ∀ z, 0 < realJacobian F z) :
    PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas
      (extendInChart e.val F) := by
  let := R.t2Space
  have hC : IsCompact (e.val.symm '' K) :=
    hK.image_of_continuousOn (e.val.continuousOn_symm.mono hKt)
  intro a ha b hb z hz
  by_cases hx : a.symm z ∈ e.val.source
  · let A : ℂ → ℂ := a.symm.trans e.val
    let B : ℂ → ℂ := e.val.symm.trans b
    have hApos : 0 < realJacobian A z :=
      preservesComplexOrientation_id R.toRiemannAtlas a ha e.val e.property z ⟨hz.1, hx⟩
    have hFt : F (A z) ∈ e.val.target :=
      plane_mapsTo_of_fixed_compl F hKt hF (e.val.map_source hx)
    have hBsource : e.val.symm (F (A z)) ∈ b.source := by
      have hz' : extendInChart e.val F (a.symm z) ∈ b.source := hz.2
      rw [extendInChart_eq e.val F hx] at hz'
      exact hz'
    have hBpos : 0 < realJacobian B (F (A z)) :=
      preservesComplexOrientation_id R.toRiemannAtlas e.val e.property b hb
        (F (A z)) ⟨hFt, hBsource⟩
    have hAd := differentiableAt_of_realJacobian_pos hApos
    have hFd := differentiableAt_of_realJacobian_pos (hpos (A z))
    have hBd := differentiableAt_of_realJacobian_pos hBpos
    have hnear : ∀ᶠ w in 𝓝 z, a.symm w ∈ e.val.source :=
      (a.continuousAt_symm hz.1).eventually (e.val.open_source.mem_nhds hx)
    have heq : riemannChartMap a (extendInChart e.val F) b =ᶠ[𝓝 z] B ∘ F ∘ A := by
      filter_upwards [hnear] with w hw
      change b (extendInChart e.val F (a.symm w)) =
        b (e.val.symm (F (e.val (a.symm w))))
      rw [extendInChart_eq e.val F hw]
    have hj : realJacobian (riemannChartMap a (extendInChart e.val F) b) z =
        realJacobian B (F (A z)) * (realJacobian F (A z) * realJacobian A z) := by
      unfold realJacobian
      rw [heq.fderiv_eq, fderiv_comp z hBd (hFd.comp z hAd), fderiv_comp z hFd hAd]
      change ((fderiv ℝ B (F (A z))).toLinearMap.comp
        ((fderiv ℝ F (A z)).toLinearMap.comp (fderiv ℝ A z).toLinearMap)).det = _
      rw [LinearMap.det_comp, LinearMap.det_comp]
    rw [hj]
    exact mul_pos hBpos (mul_pos (hpos (A z)) hApos)
  · have hxC : a.symm z ∉ e.val.symm '' K := by
      rintro ⟨w, hw, heq⟩
      exact hx (heq ▸ e.val.map_target (hKt hw))
    have hfix := extendInChart_eq_self e.val F hF hxC
    have hnear : ∀ᶠ w in 𝓝 z, a.symm w ∉ e.val.symm '' K :=
      (a.continuousAt_symm hz.1).eventually (hC.isClosed.isOpen_compl.mem_nhds hxC)
    have heq : riemannChartMap a (extendInChart e.val F) b =ᶠ[𝓝 z]
        riemannChartMap a id b := by
      filter_upwards [hnear] with w hw
      change b (extendInChart e.val F (a.symm w)) = b (a.symm w)
      rw [extendInChart_eq_self e.val F hF hw]
    have hxb : a.symm z ∈ b.source := by
      have hh : extendInChart e.val F (a.symm z) ∈ b.source := hz.2
      rwa [hfix] at hh
    have hid : 0 < realJacobian (riemannChartMap a id b) z :=
      preservesComplexOrientation_id R.toRiemannAtlas a ha b hb z ⟨hz.1, hxb⟩
    unfold realJacobian at hid ⊢
    rw [heq.fderiv_eq]
    exact hid

/-- The compact extension as an actual oriented automorphism. -/
def chartExtensionAut (R : ClosedRiemannSurface X)
    (e : OriginalComplexChart R.toRiemannSurface) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.val.target) (F : ℂ ≃ₘ[ℝ] ℂ) (hF : ∀ z, z ∉ K → F z = z)
    (hpos : ∀ z, 0 < realJacobian F z) : OrientedSurfaceAut R where
  smooth := chartExtensionDiffeomorph R.toRiemannSurface e hK hKt F hF
  orientation_preserving :=
    extendInChart_preservesComplexOrientation R.toRiemannSurface e hK hKt F hF hpos

end LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation
