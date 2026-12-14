/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffPrimitiveProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLengthUniqueness
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- An actual simple ambient cuff with the projected whole intrinsic
trace has exactly that intrinsic cuff's full BV length. Whole-group
primitivity excludes any extra winding multiplicity. -/
theorem OriginalClosedGeodesic.length_eq_original_ambient_cuff
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z))
    (hqfront : range q.curve ⊆ frontier (pantsNielsenKernel M P z))
    (r : OriginalClosedGeodesic M)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (htrace : range r.curve = pantsNielsenExtensionProjection M P z '' range q.curve) :
    q.length = r.length := by
  obtain ⟨s, hs, hsTrace, hlen, _hperiod⟩ :=
    q.exists_simple_original_pants_boundary_projection M P z hP hq hqfront
  exact hlen.symm.trans (s.length_eq_of_simple_trace_eq r hs hr (hsTrace.trans htrace.symm))

/-- Equal ordered original ambient cuff lengths determine the unchanged
original pants and all intrinsic boundary copies. Matching is by whole
projected traces, so distinct intrinsic copies may share one ambient cuff;
no intrinsic length equality or normalization certificate is supplied. -/
theorem originalPants_equivalence_of_original_ambient_cuff_lengths
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (P : Set X) (U : Set Y)
    (hP : IsHyperbolicPairOfPants M P) (hU : IsHyperbolicPairOfPants N U)
    (z : M.discCover ⁻¹' P) (w : N.discCover ⁻¹' U)
    (L : Fin 3 → Set (PantsNielsenExtension M P z))
    (K : Fin 3 → Set (PantsNielsenExtension N U w))
    (hLinj : Function.Injective L) (hKinj : Function.Injective K)
    (hLall : range L = {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
      connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T})
    (hKall : range K = {T | ∃ x ∈ frontier (pantsNielsenKernel N U w),
      connectedComponentIn (frontier (pantsNielsenKernel N U w)) x = T})
    (b : Fin 3 → OriginalClosedGeodesic M) (c : Fin 3 → OriginalClosedGeodesic N)
    (hb : ∀ i, Function.Injective ((b i).periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range (b i).curve = pantsNielsenExtensionProjection M P z '' L i)
    (hc : ∀ i, Function.Injective ((c i).periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      range (c i).curve = pantsNielsenExtensionProjection N U w '' K i)
    (hlen : ∀ i, (b i).length = (c i).length) :
    RiemannConformallyEquivalent (pantsOriginalRiemannSurface M P hP)
      (pantsOriginalRiemannSurface N U hU) ∧
    ∃ f : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N U w,
      RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
        (pantsNielsenExtensionRiemannSurface N U w).toRiemannAtlas f ∧
      f '' pantsNielsenKernel M P z = pantsNielsenKernel N U w ∧
      ∀ i, f '' L i = K i := by
  classical
  let hKP := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let hKU := pantsOriginalKernel_isHyperbolicPairOfPants N U w hU
  have hchooseP (i : Fin 3) : ∃ q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
      range q.curve = L i ∧ q.length = (b i).length := by
    have hm : L i ∈ {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
        connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T} := hLall ▸ mem_range_self i
    obtain ⟨x, hx, hxi⟩ := hm
    obtain ⟨q, hq, hqtrace⟩ := hKP.2.2.2 x hx
    have htrace : range q.curve = L i := hqtrace.trans hxi
    have hqfront : range q.curve ⊆ frontier (pantsNielsenKernel M P z) := by
      rw [hqtrace]
      exact connectedComponentIn_subset _ _
    have hprojected : range (b i).curve = pantsNielsenExtensionProjection M P z '' range q.curve := by
      rw [htrace]
      exact (hb i).2
    exact ⟨q, hq, htrace, q.length_eq_original_ambient_cuff M P z hP hq hqfront (b i) (hb i).1 hprojected⟩
  have hchooseU (i : Fin 3) : ∃ q : OriginalClosedGeodesic (pantsNielsenExtensionModel N U w),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension N U w) ∧
      range q.curve = K i ∧ q.length = (c i).length := by
    have hm : K i ∈ {T | ∃ x ∈ frontier (pantsNielsenKernel N U w),
        connectedComponentIn (frontier (pantsNielsenKernel N U w)) x = T} := hKall ▸ mem_range_self i
    obtain ⟨x, hx, hxi⟩ := hm
    obtain ⟨q, hq, hqtrace⟩ := hKU.2.2.2 x hx
    have htrace : range q.curve = K i := hqtrace.trans hxi
    have hqfront : range q.curve ⊆ frontier (pantsNielsenKernel N U w) := by
      rw [hqtrace]
      exact connectedComponentIn_subset _ _
    have hprojected : range (c i).curve = pantsNielsenExtensionProjection N U w '' range q.curve := by
      rw [htrace]
      exact (hc i).2
    exact ⟨q, hq, htrace, q.length_eq_original_ambient_cuff N U w hU hq hqfront (c i) (hc i).1 hprojected⟩
  choose qP hqP using hchooseP
  choose qU hqU using hchooseU
  apply originalPants_equivalence_of_intrinsic_cuff_lengths_proved M N P U hP hU z w
    L K hLinj hKinj hLall hKall
  exact ⟨qP, qU, fun i => ⟨(hqP i).1, (hqP i).2.1⟩,
    fun i => ⟨(hqU i).1, (hqU i).2.1⟩,
    fun i => (hqP i).2.2.trans ((hlen i).trans (hqU i).2.2.symm)⟩

end LowDimensionalTopology.Geometry.Surfaces
