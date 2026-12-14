/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlasGluing
public import LowDimensionalTopology.Geometry.Teichmuller.DiscCoverGaussianCurvature

/-! A genuine analytic local disk atlas with actual Möbius overlap germs
on the same compact target determines precisely its native hyperbolic
metric density. The proof constructs the chart-independent ratio and
uses the curvature equations at its actual maximum and minimum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology InnerProductSpace
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic Auxiliary.Analysis
universe u v

private theorem log_density_ratio_nonpos_of_localMax
    {ρ σ : ℂ → ℝ} {z : ℂ} (hρ : ContDiffAt ℝ 2 ρ z) (hσ : ContDiffAt ℝ 2 σ z)
    (hρp : 0 < ρ z) (hσp : 0 < σ z)
    (hρK : gaussianDensityValue ρ z = -1) (hσK : gaussianDensityValue σ z = -1)
    (hm : IsLocalMax (fun w => Real.log (ρ w) - Real.log (σ w)) z) :
    Real.log (ρ z) - Real.log (σ z) ≤ 0 := by
  have hLρ := hρ.log hρp.ne'
  have hLσ := hσ.log hσp.ne'
  have hΔ := laplacian_nonpos_of_localMax hm (hLρ.sub hLσ)
  change Laplacian.laplacian ((fun w => Real.log (ρ w)) -
    (fun w => Real.log (σ w))) z ≤ 0 at hΔ
  rw [hLρ.laplacian_sub hLσ] at hΔ
  unfold gaussianDensityValue at hρK hσK
  have hρL := (div_eq_iff (mul_ne_zero two_ne_zero hρp.ne')).mp hρK
  have hσL := (div_eq_iff (mul_ne_zero two_ne_zero hσp.ne')).mp hσK
  have hle : ρ z ≤ σ z := by linarith
  linarith [Real.log_le_log hρp hle]

variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {ι : Type v} (H : ι → OpenPartialHomeomorph X ℂ)
variable (hcover : ∀ x : X, ∃ i, x ∈ (H i).source)
variable (ha : ∀ i (e : OriginalComplexChart R.toRiemannSurface),
  AnalyticOnNhd ℂ (e.val.symm.trans (H i)) (e.val.symm.trans (H i)).source)
variable (hd : ∀ i z, z ∈ (H i).target → ‖z‖ < 1)
variable (hoverlap : ∀ i j x, x ∈ (H i).source → x ∈ (H j).source →
  ∃ a c : ℂ, ∃ _hdet : Complex.normSq a - Complex.normSq c = 1,
    (H j : X → ℂ) =ᶠ[𝓝 x] discFractionalMap a c ∘ (H i : X → ℂ))

include hcover ha hd hoverlap in
/-- Raw local hyperbolic coordinates with actual normalized Möbius overlap
germs recover the complete original native metric densities on a compact
target. A target isometry, tensor, or geodesic-boundary equality is not a premise. -/
theorem density_eq_native (G : AtlasInducedMetric R.toRiemannSurface)
    (hG : ∀ x, G.gaussianCurvature x = -1) :
    ∀ (i : ι) (e : OriginalComplexChart R.toRiemannSurface) (x : X),
      x ∈ (H i).source → x ∈ e.val.source → density e (H i) x = G.density e x := by
  let := R.compactSpace
  let : Nonempty X := R.nonempty
  let φ : X → ℝ := fun x => Real.log (ratio H hcover G x)
  have hφ : Continuous φ := (ratio_continuous H hcover ha hd hoverlap G).log
    (fun x => (ratio_pos H hcover ha hd hoverlap G x).ne')
  have hlocal (i : ι) (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ)
      (hz : z ∈ (e.val.symm.trans (H i)).source) :
      φ (e.val.symm z) =
        Real.log (localPoincarePullbackDensity (e.val.symm.trans (H i)) z) -
          Real.log (G.coordinateDensity e z) := by
    have he : e.val.symm z ∈ e.val.source := e.val.map_target hz.1
    rw [show φ (e.val.symm z) = Real.log (ratio H hcover G (e.val.symm z)) from rfl,
      ratio_eq_local H hcover ha hd hoverlap G i e (e.val.symm z) hz.2 he]
    have hρp := density_pos e (H i) (ha i e) (hd i) (e.val.symm z) he hz.2
    rw [Real.log_div hρp.ne' (G.density_pos e _ he).ne']
    unfold density
    rw [e.val.right_inv hz.1]
    rfl
  have hbound (b : Bool) (x : X)
      (hmax : IsMaxOn (fun y => if b then φ y else -φ y) univ x) :
      (if b then φ x else -φ x) ≤ 0 := by
    obtain ⟨i, hi⟩ := hcover x
    let e := chosenNativeChart (R := R.toRiemannSurface) x
    have he : x ∈ e.val.source := (R.cover x).choose_spec.2
    let F := e.val.symm.trans (H i)
    let ρ := localPoincarePullbackDensity F
    let σ := G.coordinateDensity e
    have hz : e.val x ∈ F.source := coordinate_mem e (H i) x he hi
    have hρdata := localPoincarePullbackDensity_smooth_pos F (ha i e) (coordinate_disc e (H i) (hd i))
    have hρ : ContDiffAt ℝ 2 ρ (e.val x) :=
      ((hρdata.1 _ hz).contDiffAt (F.open_source.mem_nhds hz)).of_le (by simp)
    have hσ : ContDiffAt ℝ 2 σ (e.val x) :=
      ((G.coordinateDensity_contDiffOn e).contDiffAt
        (e.val.open_target.mem_nhds (e.val.map_source he))).of_le (by simp)
    have hρp : 0 < ρ (e.val x) := hρdata.2 _ hz
    have hσp : 0 < σ (e.val x) := G.coordinateDensity_pos e (e.val.map_source he)
    have hρK : gaussianDensityValue ρ (e.val x) = -1 :=
      localPoincarePullbackDensity_gaussian F (ha i e) (coordinate_disc e (H i) (hd i)) _ hz
    have hσK : gaussianDensityValue σ (e.val x) = -1 := by
      have hh := (G.gaussianCurvature_eq_coordinate e x he).symm.trans (hG x)
      exact hh
    have hv : φ x = Real.log (ρ (e.val x)) - Real.log (σ (e.val x)) := by
      simpa only [e.val.left_inv he] using hlocal i e (e.val x) hz
    cases b
    · have hm : IsLocalMax (fun w => Real.log (σ w) - Real.log (ρ w)) (e.val x) := by
        filter_upwards [F.open_source.mem_nhds hz] with z hzz
        have hh := hmax (mem_univ (e.val.symm z))
        change -φ (e.val.symm z) ≤ -φ x at hh
        rw [hlocal i e z hzz, hv] at hh
        linarith
      have hh := log_density_ratio_nonpos_of_localMax hσ hρ hσp hρp hσK hρK hm
      change -φ x ≤ 0
      linarith
    · have hm : IsLocalMax (fun w => Real.log (ρ w) - Real.log (σ w)) (e.val x) := by
        filter_upwards [F.open_source.mem_nhds hz] with z hzz
        have hh := hmax (mem_univ (e.val.symm z))
        change φ (e.val.symm z) ≤ φ x at hh
        rw [hlocal i e z hzz, hv] at hh
        exact hh
      have hh := log_density_ratio_nonpos_of_localMax hρ hσ hρp hσp hρK hσK hm
      change φ x ≤ 0
      linarith
  obtain ⟨x, _hx, hmax⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set X).Nonempty) hφ.continuousOn
  have hmax' : IsMaxOn (fun y => if true then φ y else -φ y) univ x := hmax
  have hφle (y : X) : φ y ≤ 0 := (hmax (mem_univ y)).trans (hbound true x hmax')
  obtain ⟨w, _hw, hmaxn⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set X).Nonempty) hφ.neg.continuousOn
  have hmaxn' : IsMaxOn (fun y => if false then φ y else -φ y) univ w := hmaxn
  have hφge (y : X) : 0 ≤ φ y := by
    have hh := (hmaxn (mem_univ y)).trans (hbound false w hmaxn')
    change -φ y ≤ 0 at hh
    linarith
  have hratio (y : X) : ratio H hcover G y = 1 := by
    have hh := congrArg Real.exp (le_antisymm (hφle y) (hφge y))
    simpa only [φ, Real.exp_log (ratio_pos H hcover ha hd hoverlap G y), Real.exp_zero] using hh
  intro i e y hi he
  have hh := hratio y
  rw [ratio_eq_local H hcover ha hd hoverlap G i e y hi he] at hh
  exact (div_eq_one_iff_eq (G.density_pos e y he).ne').mp hh

include hcover ha hd hoverlap in
/-- In particular, the raw local analytic charts recover precisely the
metric associated to any given actual hyperbolic target model. -/
theorem density_eq_discCover (N : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∀ (i : ι) (e : OriginalComplexChart R.toRiemannSurface) (x : X),
      x ∈ (H i).source → x ∈ e.val.source →
        density e (H i) x = (discCoverAtlasInducedMetric N).density e x :=
  density_eq_native R H hcover ha hd hoverlap (discCoverAtlasInducedMetric N)
    (discCoverAtlasInducedMetric_gaussianCurvature N)

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
