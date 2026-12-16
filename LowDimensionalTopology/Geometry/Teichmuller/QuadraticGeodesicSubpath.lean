module

public import LowDimensionalTopology.Geometry.Teichmuller.NativePathIntervalFibers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticFiniteTraceLength
public import LowDimensionalTopology.Geometry.Teichmuller.NativeLiftedQuadraticIntervalLength
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGlobalMinimizer
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticProjectionDistance
public import Mathlib.Topology.Subpath

/-! # Restriction of a quadratic geodesic to a subinterval -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem isPhiGeodesic_subpath_of_lt
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (q : S → ℂ → ℂ)
    {a b : S} (γ : Path a b) (hγ : IsPhiGeodesicRS q γ)
    (s t : unitInterval) (hst : s < t) : IsPhiGeodesicRS q (γ.subpath s t) := by
  let δ := γ.subpath s t
  let l : ℝ := (t : ℝ) - (s : ℝ)
  let A : ℝ → ℝ := fun u => l * u + (s : ℝ)
  have hl : 0 < l := sub_pos.mpr hst
  have hcomb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (Icc.convexComb s t ⟨u, hu⟩ : ℝ) = A u := by
    rw [Icc.coe_convexComb]
    dsimp only [A, l]
    ring
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, A u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    rw [← hcomb u hu]
    exact (Icc.convexComb s t ⟨u, hu⟩).property
  have hext : ∀ u ∈ Icc (0 : ℝ) 1, δ.extend u = γ.extend (A u) := by
    intro u hu
    rw [Path.extend_apply δ hu]
    change γ (Icc.convexComb s t ⟨u, hu⟩) = γ.extend (A u)
    rw [Path.extend_apply γ (hA u hu)]
    exact congrArg (fun v : unitInterval => γ v) (Subtype.ext (hcomb u hu))
  intro r₀ hr₀
  obtain ⟨d, hd, hloc⟩ := hγ (A r₀) (hA r₀ hr₀)
  have hcancel : l * (d / l) = d := by field_simp [hl.ne']
  refine ⟨d / l, div_pos hd hl, ?_⟩
  intro x hx y hy hleft hxy hright
  have hxA : A r₀ - d < A x := by
    have h := mul_lt_mul_of_pos_left hleft hl
    dsimp only [A]
    nlinarith [hcancel]
  have hyA : A y < A r₀ + d := by
    have h := mul_lt_mul_of_pos_left hright hl
    dsimp only [A]
    nlinarith [hcancel]
  have hxyA : A x < A y := by
    dsimp only [A]
    linarith [mul_lt_mul_of_pos_left hxy hl]
  have hold := hloc (A x) (hA x hx) (A y) (hA y hy) hxA hxyA hyA
  apply le_antisymm
  · have hup := s25i_transport (q := q) γ δ hl hxy.le (fun u hu =>
      hext u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩)
    change phiLengthOn q δ x y ≤ phiLengthOn q γ (A x) (A y) at hup
    rw [hold, ← hext x hx, ← hext y hy] at hup
    exact hup
  · obtain ⟨η, _, hη⟩ := s25i_subpath_length (q := q) δ hx.1 hxy hy.2
    exact (iInf_le (fun ζ : Path (δ.extend x) (δ.extend y) => phiLengthPath q ζ) η).trans hη

end LowDimensionalTopology.Geometry.Teichmuller
