/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlasRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.DiscCoverPoincareMetric

/-! The actual transition from a native covering sheet to each raw
hyperbolic atlas chart preserves the original Poincaré density. Its
geometric density equation is derived from the compact atlas comparison,
rather than imposed as an isometry certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic Auxiliary.Analysis
universe u v
variable {X : Type u} [TopologicalSpace X] {R : RiemannSurface X}

/-- Equal actual native-coordinate densities cancel the same nonzero
coordinate derivative and determine the true transition density. -/
theorem transition_density_of_equal_native_density
    (e : OriginalComplexChart R) (H K : OpenPartialHomeomorph X ℂ)
    (hH : AnalyticOnNhd ℂ (e.val.symm.trans H) (e.val.symm.trans H).source)
    (hK : AnalyticOnNhd ℂ (e.val.symm.trans K) (e.val.symm.trans K).source)
    (x : X) (he : x ∈ e.val.source) (hxH : x ∈ H.source) (hxK : x ∈ K.source)
    (heq : density e H x = density e K x) :
    localPoincarePullbackDensity (H.symm.trans K) (H x) = poincareLengthDensity (H x) ^ 2 := by
  let F := e.val.symm.trans H
  let G := e.val.symm.trans K
  let T := H.symm.trans K
  have hzF := coordinate_mem e H x he hxH
  have hzG := coordinate_mem e K x he hxK
  have hFval : F (e.val x) = H x := by change H (e.val.symm (e.val x)) = _; rw [e.val.left_inv he]
  have hFx : H x ∈ F.target := hFval ▸ F.map_source hzF
  have hInv := openPartialHomeomorph_analytic_inverse F hH
  have hneari : (T : ℂ → ℂ) =ᶠ[𝓝 (H x)] (G : ℂ → ℂ) ∘ (F.symm : ℂ → ℂ) := by
    filter_upwards [F.open_target.mem_nhds hFx] with z hz
    have hze : H.symm z ∈ e.val.source := hz.2
    change K (H.symm z) = K (e.val.symm (e.val (H.symm z)))
    rw [e.val.left_inv hze]
  have hFiv : F.symm (H x) = e.val x := by rw [← hFval, F.left_inv hzF]
  have hTd : DifferentiableAt ℂ T (H x) := by
    have hGd : DifferentiableAt ℂ G (F.symm (H x)) := by rw [hFiv]; exact (hK _ hzG).differentiableAt
    exact (hGd.comp _ (hInv _ hFx).differentiableAt).congr_of_eventuallyEq hneari
  have hnear : (G : ℂ → ℂ) =ᶠ[𝓝 (e.val x)] (T : ℂ → ℂ) ∘ (F : ℂ → ℂ) := by
    filter_upwards [F.open_source.mem_nhds hzF] with z hz
    have hzH : e.val.symm z ∈ H.source := hz.2
    change K (e.val.symm z) = K (H.symm (H (e.val.symm z)))
    rw [H.left_inv hzH]
  have hcomp := localPoincarePullbackDensity_comp_germ hnear
    (by rwa [hFval]) (hH _ hzF).differentiableAt
  have hd : ‖deriv F (e.val x)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (openPartialHomeomorph_analytic_forward_deriv_ne_zero F hH _ hzF))
  have hh : poincareLengthDensity (H x) ^ 2 * ‖deriv F (e.val x)‖ ^ 2 =
      localPoincarePullbackDensity T (H x) * ‖deriv F (e.val x)‖ ^ 2 := by
    change localPoincarePullbackDensity F (e.val x) = _ at heq
    calc
      _ = localPoincarePullbackDensity F (e.val x) := by
        unfold localPoincarePullbackDensity
        rw [hFval]
      _ = localPoincarePullbackDensity G (e.val x) := heq
      _ = _ := by rw [hcomp, hFval]
  exact (mul_right_cancel₀ hd hh).symm

/-- Genuine analytic coordinates have an analytic transition at the actual
shared point, even when neither coordinate belongs to the original atlas. -/
theorem transition_analyticAt_native
    (e : OriginalComplexChart R) (H K : OpenPartialHomeomorph X ℂ)
    (hH : AnalyticOnNhd ℂ (e.val.symm.trans H) (e.val.symm.trans H).source)
    (hK : AnalyticOnNhd ℂ (e.val.symm.trans K) (e.val.symm.trans K).source)
    (x : X) (he : x ∈ e.val.source) (hxH : x ∈ H.source) (hxK : x ∈ K.source) :
    AnalyticAt ℂ (H.symm.trans K) (H x) := by
  let F := e.val.symm.trans H
  let G := e.val.symm.trans K
  let T := H.symm.trans K
  have hzF := coordinate_mem e H x he hxH
  have hzG := coordinate_mem e K x he hxK
  have hFval : F (e.val x) = H x := by
    change H (e.val.symm (e.val x)) = _
    rw [e.val.left_inv he]
  have hFx : H x ∈ F.target := hFval ▸ F.map_source hzF
  have hInv := openPartialHomeomorph_analytic_inverse F hH
  have hnear : (G : ℂ → ℂ) ∘ (F.symm : ℂ → ℂ) =ᶠ[𝓝 (H x)] (T : ℂ → ℂ) := by
    filter_upwards [F.open_target.mem_nhds hFx] with z hz
    have hze : H.symm z ∈ e.val.source := hz.2
    change K (e.val.symm (e.val (H.symm z))) = K (H.symm z)
    rw [e.val.left_inv hze]
  have hFiv : F.symm (H x) = e.val x := by rw [← hFval, F.left_inv hzF]
  have hGa : AnalyticAt ℂ G (F.symm (H x)) := by rw [hFiv]; exact hK _ hzG
  exact (hGa.comp (hInv _ hFx)).congr hnear

/-- The finite disk coordinate of one actual inverse native covering sheet. -/
def nativeSheetChart (l : OpenPartialHomeomorph extendedUnitDisc X) : OpenPartialHomeomorph X ℂ :=
  l.symm.trans discFiniteChart

/-- This raw chart is analytic in every original native coordinate. -/
theorem nativeSheetChart_analytic (N : HyperbolicSurfaceModel R)
    (l : OpenPartialHomeomorph extendedUnitDisc X) (hl : N.discCover = (l : extendedUnitDisc → X))
    (e : OriginalComplexChart R) :
    AnalyticOnNhd ℂ (e.val.symm.trans (nativeSheetChart l))
      (e.val.symm.trans (nativeSheetChart l)).source := by
  intro z hz
  have hzc : z ∈ (discCoverSheetCoordinate e l).source := ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
  exact discCoverSheetCoordinate_analytic N e l hl z hzc

/-- Its actual density is precisely the same native target density. -/
theorem nativeSheetChart_density (N : HyperbolicSurfaceModel R)
    (l : OpenPartialHomeomorph extendedUnitDisc X) (hl : N.discCover = (l : extendedUnitDisc → X))
    (e : OriginalComplexChart R) (x : X) (he : x ∈ e.val.source) (hlx : x ∈ l.target) :
    density e (nativeSheetChart l) x = (discCoverAtlasInducedMetric N).density e x := by
  exact (DiscCoverMetricConstruction.density_eq_sheet N e l hl x ⟨he, hlx⟩).symm

/-- The chart source is exactly the original covering sheet's target. -/
theorem nativeSheetChart_source (l : OpenPartialHomeomorph extendedUnitDisc X) :
    (nativeSheetChart l).source = l.target := by
  ext x
  change (x ∈ l.target ∧ l.symm x ∈ discFiniteChart.source) ↔ x ∈ l.target
  rw [discFiniteChart_source]
  simp only [mem_univ, and_true]

variable (S : ClosedRiemannSurface X) {ι : Type v} (H : ι → OpenPartialHomeomorph X ℂ)
variable (hcover : ∀ x : X, ∃ i, x ∈ (H i).source)
variable (ha : ∀ i (e : OriginalComplexChart S.toRiemannSurface),
  AnalyticOnNhd ℂ (e.val.symm.trans (H i)) (e.val.symm.trans (H i)).source)
variable (hd : ∀ i z, z ∈ (H i).target → ‖z‖ < 1)
variable (hoverlap : ∀ i j x, x ∈ (H i).source → x ∈ (H j).source →
  ∃ a c : ℂ, ∃ _hdet : Complex.normSq a - Complex.normSq c = 1,
    (H j : X → ℂ) =ᶠ[𝓝 x] discFractionalMap a c ∘ (H i : X → ℂ))

include hcover ha hd hoverlap in
/-- The actual native covering-sheet transition to each raw chart obeys
the full Poincaré density equation at every point of its genuine domain.
The transition is constructed from the same specified covering sheet. -/
theorem native_cover_transition_density (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (l : OpenPartialHomeomorph extendedUnitDisc X) (hl : N.discCover = (l : extendedUnitDisc → X))
    (i : ι) (z : ℂ) (hz : z ∈ ((nativeSheetChart l).symm.trans (H i)).source) :
    localPoincarePullbackDensity ((nativeSheetChart l).symm.trans (H i)) z =
      poincareLengthDensity z ^ 2 := by
  let K := nativeSheetChart l
  let x := K.symm z
  let e := chosenNativeChart (R := S.toRiemannSurface) x
  have he : x ∈ e.val.source := (S.cover x).choose_spec.2
  have hxK : x ∈ K.source := K.map_target hz.1
  have hxl : x ∈ l.target := by rwa [nativeSheetChart_source] at hxK
  have hxi : x ∈ (H i).source := hz.2
  have hρ : density e K x = density e (H i) x :=
    (nativeSheetChart_density N l hl e x he hxl).trans
      (density_eq_discCover S H hcover ha hd hoverlap N i e x hxi he).symm
  have hh := transition_density_of_equal_native_density e K (H i)
    (nativeSheetChart_analytic N l hl e) (ha i e) x he hxK hxi hρ
  rw [K.right_inv hz.1] at hh
  exact hh

include ha in
/-- The same actual native-sheet transition is holomorphic on its full
actual domain; no target isometry or endpoint data is assumed. -/
theorem native_cover_transition_analytic (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (l : OpenPartialHomeomorph extendedUnitDisc X) (hl : N.discCover = (l : extendedUnitDisc → X))
    (i : ι) :
    AnalyticOnNhd ℂ ((nativeSheetChart l).symm.trans (H i))
      ((nativeSheetChart l).symm.trans (H i)).source := by
  intro z hz
  let K := nativeSheetChart l
  let x := K.symm z
  let e := chosenNativeChart (R := S.toRiemannSurface) x
  have he : x ∈ e.val.source := (S.cover x).choose_spec.2
  have hxK : x ∈ K.source := K.map_target hz.1
  have hxi : x ∈ (H i).source := hz.2
  have hh := transition_analyticAt_native e K (H i)
    (nativeSheetChart_analytic N l hl e) (ha i e) x he hxK hxi
  rw [K.right_inv hz.1] at hh
  exact hh

/-- The actual native-sheet transition has its whole source in the original disk. -/
theorem native_cover_transition_source_disc
    (l : OpenPartialHomeomorph extendedUnitDisc X) (i : ι) :
    ∀ z ∈ ((nativeSheetChart l).symm.trans (H i)).source, ‖z‖ < 1 := by
  intro z hz
  have hh : z ∈ discFiniteChart.target := hz.1.1
  simpa only [discFiniteChart_target, Metric.mem_ball, dist_zero_right] using hh

include hd in
/-- Its whole actual target also remains in the same original unit disk. -/
theorem native_cover_transition_target_disc
    (l : OpenPartialHomeomorph extendedUnitDisc X) (i : ι) :
    ∀ z ∈ ((nativeSheetChart l).symm.trans (H i)).target, ‖z‖ < 1 := by
  intro z hz
  exact hd i z hz.1

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
