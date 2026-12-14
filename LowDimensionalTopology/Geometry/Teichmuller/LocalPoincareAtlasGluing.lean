/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareChartDensity
public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricGaussianRigidity

/-! Genuine analytic disk charts with actual Möbius overlap germs give a
well-defined positive continuous ratio to any native compatible metric.
The global ratio is constructed from the charts, with every local formula
proved independent of both chart choices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic Auxiliary.Analysis
universe u v
variable {X : Type u} [TopologicalSpace X] {R : RiemannSurface X}
variable {ι : Type v}

/-- The raw disk-chart density in the given original native coordinates. -/
def density (e : OriginalComplexChart R) (H : OpenPartialHomeomorph X ℂ) (x : X) : ℝ :=
  localPoincarePullbackDensity (e.val.symm.trans H) (e.val x)

/-- The same coordinate point really belongs to the actual transition domain. -/
theorem coordinate_mem (e : OriginalComplexChart R) (H : OpenPartialHomeomorph X ℂ)
    (x : X) (he : x ∈ e.val.source) (hH : x ∈ H.source) :
    e.val x ∈ (e.val.symm.trans H).source := by
  refine ⟨e.val.map_source he, ?_⟩
  change e.val.symm (e.val x) ∈ H.source
  rwa [e.val.left_inv he]

/-- Disk-valuedness is inherited from the actual chart's target. -/
theorem coordinate_disc (e : OriginalComplexChart R) (H : OpenPartialHomeomorph X ℂ)
    (hdisc : ∀ z ∈ H.target, ‖z‖ < 1) :
    ∀ z ∈ (e.val.symm.trans H).source, ‖(e.val.symm.trans H) z‖ < 1 := by
  intro z hz
  exact hdisc _ (H.map_source hz.2)

/-- Each raw local density is strictly positive at every point where its
original and hyperbolic charts are both defined. -/
theorem density_pos (e : OriginalComplexChart R) (H : OpenPartialHomeomorph X ℂ)
    (ha : AnalyticOnNhd ℂ (e.val.symm.trans H) (e.val.symm.trans H).source)
    (hd : ∀ z ∈ H.target, ‖z‖ < 1) (x : X)
    (he : x ∈ e.val.source) (hH : x ∈ H.source) : 0 < density e H x :=
  (localPoincarePullbackDensity_smooth_pos _ ha (coordinate_disc e H hd)).2 _
    (coordinate_mem e H x he hH)

/-- Local analyticity supplies ordinary continuity on the unchanged carrier. -/
theorem density_continuousAt (e : OriginalComplexChart R) (H : OpenPartialHomeomorph X ℂ)
    (ha : AnalyticOnNhd ℂ (e.val.symm.trans H) (e.val.symm.trans H).source)
    (hd : ∀ z ∈ H.target, ‖z‖ < 1) (x : X)
    (he : x ∈ e.val.source) (hH : x ∈ H.source) : ContinuousAt (density e H) x := by
  let F := e.val.symm.trans H
  have hz := coordinate_mem e H x he hH
  have hρ := ((localPoincarePullbackDensity_smooth_pos F ha (coordinate_disc e H hd)).1
    _ hz).contDiffAt (F.open_source.mem_nhds hz)
  exact hρ.continuousAt.comp (e.val.continuousAt he)

/-- Changing the original native coordinate gives its actual squared
holomorphic derivative factor. -/
theorem density_change_coordinates (e f : OriginalComplexChart R)
    (H : OpenPartialHomeomorph X ℂ)
    (ha : ∀ c : OriginalComplexChart R,
      AnalyticOnNhd ℂ (c.val.symm.trans H) (c.val.symm.trans H).source)
    (x : X) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (hH : x ∈ H.source) :
    density e H x = density f H x * ‖deriv (e.val.symm.trans f.val) (e.val x)‖ ^ 2 := by
  let F := e.val.symm.trans H
  let G := f.val.symm.trans H
  let T := e.val.symm.trans f.val
  have hzT := coordinate_mem e f.val x he hf
  have hzG := coordinate_mem f H x hf hH
  have hnear : (F : ℂ → ℂ) =ᶠ[𝓝 (e.val x)] (G : ℂ → ℂ) ∘ (T : ℂ → ℂ) := by
    filter_upwards [T.open_source.mem_nhds hzT] with z hz
    change H (e.val.symm z) = H (f.val.symm (f.val (e.val.symm z)))
    have hz' : e.val.symm z ∈ f.val.source := hz.2
    rw [f.val.left_inv hz']
  have hTval : T (e.val x) = f.val x := by
    change f.val (e.val.symm (e.val x)) = f.val x
    rw [e.val.left_inv he]
  have hG : DifferentiableAt ℂ G (T (e.val x)) := by
    rw [hTval]
    exact (ha f _ hzG).differentiableAt
  have hT : DifferentiableAt ℂ T (e.val x) :=
    (R.compatible e.val e.property f.val f.property _ hzT).differentiableAt
  exact (localPoincarePullbackDensity_comp_germ hnear hG hT).trans
    (by rw [hTval]; rfl)

/-- Genuine disk Möbius overlap germs remove the choice of local
hyperbolic coordinate, in each unchanged native coordinate. -/
theorem density_eq_of_normalized_overlap (e : OriginalComplexChart R)
    (H K : OpenPartialHomeomorph X ℂ)
    (hHa : AnalyticOnNhd ℂ (e.val.symm.trans H) (e.val.symm.trans H).source)
    (hHd : ∀ z ∈ H.target, ‖z‖ < 1)
    (x : X) (he : x ∈ e.val.source) (hH : x ∈ H.source)
    (a c : ℂ) (hdet : Complex.normSq a - Complex.normSq c = 1)
    (hnear : (K : X → ℂ) =ᶠ[𝓝 x] discFractionalMap a c ∘ (H : X → ℂ)) :
    density e H x = density e K x := by
  have hz := coordinate_mem e H x he hH
  have hnear' : (e.val.symm.trans K : ℂ → ℂ) =ᶠ[𝓝 (e.val x)]
      discFractionalMap a c ∘ (e.val.symm.trans H : ℂ → ℂ) :=
    (e.val.tendsto_symm he).eventually hnear
  exact localPoincarePullbackDensity_eq_of_normalized_germ (hHa _ hz).differentiableAt
    (coordinate_disc e H hHd _ hz) a c hdet hnear'

variable (H : ι → OpenPartialHomeomorph X ℂ)
variable (hcover : ∀ x : X, ∃ i, x ∈ (H i).source)
variable (ha : ∀ i (e : OriginalComplexChart R),
  AnalyticOnNhd ℂ (e.val.symm.trans (H i)) (e.val.symm.trans (H i)).source)
variable (hd : ∀ i z, z ∈ (H i).target → ‖z‖ < 1)
variable (hoverlap : ∀ i j x, x ∈ (H i).source → x ∈ (H j).source →
  ∃ a c : ℂ, ∃ _hdet : Complex.normSq a - Complex.normSq c = 1,
    (H j : X → ℂ) =ᶠ[𝓝 x] discFractionalMap a c ∘ (H i : X → ℂ))
variable (G : AtlasInducedMetric R)

include ha hd hoverlap in
/-- Both original-coordinate and local-hyperbolic-coordinate choices give
one actual scalar ratio to the fixed native metric. -/
theorem density_ratio_independent (i j : ι) (e f : OriginalComplexChart R)
    (x : X) (hi : x ∈ (H i).source) (hj : x ∈ (H j).source)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) :
    density e (H i) x / G.density e x = density f (H j) x / G.density f x := by
  obtain ⟨a, c, hdet, hnear⟩ := hoverlap i j x hi hj
  rw [density_eq_of_normalized_overlap e (H i) (H j) (ha i e) (hd i) x he hi a c hdet hnear]
  apply (div_eq_div_iff (G.density_pos e x he).ne' (G.density_pos f x hf).ne').mpr
  rw [density_change_coordinates e f (H j) (ha j) x he hf hj,
    G.density_change_coordinates e f x he hf]
  ring

/-- A selected raw chart at the same actual point. -/
def chosenIndex (x : X) : ι := (hcover x).choose

/-- A selected native chart at the same actual point. -/
def chosenNativeChart (x : X) : OriginalComplexChart R :=
  ⟨(R.cover x).choose, (R.cover x).choose_spec.1⟩

/-- The actual glued density ratio; the later local formula removes both choices. -/
def ratio (x : X) : ℝ :=
  density (chosenNativeChart (R := R) x) (H (chosenIndex H hcover x)) x /
    G.density (chosenNativeChart (R := R) x) x

include ha hd hoverlap in
/-- Every raw local chart gives exactly the constructed global ratio. -/
theorem ratio_eq_local (i : ι) (e : OriginalComplexChart R) (x : X)
    (hi : x ∈ (H i).source) (he : x ∈ e.val.source) :
    ratio H hcover G x = density e (H i) x / G.density e x :=
  density_ratio_independent H ha hd hoverlap G _ i _ e x
    (hcover x).choose_spec hi (R.cover x).choose_spec.2 he

include ha hd hoverlap in
/-- The glued ratio is strictly positive on the unchanged original carrier. -/
theorem ratio_pos (x : X) : 0 < ratio H hcover G x := by
  obtain ⟨i, hi⟩ := hcover x
  let e := chosenNativeChart (R := R) x
  have he : x ∈ e.val.source := (R.cover x).choose_spec.2
  rw [ratio_eq_local H hcover ha hd hoverlap G i e x hi he]
  exact div_pos (density_pos e (H i) (ha i e) (hd i) x he hi) (G.density_pos e x he)

include ha hd hoverlap in
/-- Local positive smooth Poincaré formulas make the genuinely glued ratio
continuous, despite the varying chart choices in its definition. -/
theorem ratio_continuous : Continuous (ratio H hcover G) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i, hi⟩ := hcover x
  let e := chosenNativeChart (R := R) x
  have he : x ∈ e.val.source := (R.cover x).choose_spec.2
  have hρ := density_continuousAt e (H i) (ha i e) (hd i) x he hi
  have hG := (G.density_smooth e).continuousOn.continuousAt (e.val.open_source.mem_nhds he)
  apply (hρ.div hG (G.density_pos e x he).ne').congr_of_eventuallyEq
  filter_upwards [(H i).open_source.mem_nhds hi, e.val.open_source.mem_nhds he] with y hyi hye
  exact ratio_eq_local H hcover ha hd hoverlap G i e y hyi hye

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
