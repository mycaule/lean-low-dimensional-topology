/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalProperLineCrosscut
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies

/-! The whole actual proper line is straightened by a genuine ambient
isotopy of the closed disc, fixing every boundary point at every time.
The increasing interior clock is retained pointwise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open TauCeti

def canonicalDiscDiameter (t : I) : ℂ := ((2 * (t : ℝ) - 1 : ℝ) : ℂ)

theorem canonicalDiscDiameter_continuous : Continuous canonicalDiscDiameter := by
  unfold canonicalDiscDiameter
  fun_prop

theorem canonicalDiscDiameter_injective : Function.Injective canonicalDiscDiameter := by
  intro s t h
  apply Subtype.ext
  have hh := congrArg Complex.re h
  simp only [canonicalDiscDiameter, Complex.ofReal_re] at hh
  linarith

theorem canonicalDiscDiameter_interior (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    canonicalDiscDiameter t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, canonicalDiscDiameter, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  have h0 : 0 < (t : ℝ) := ht.1
  have h1 : (t : ℝ) < 1 := ht.2
  constructor <;> linarith

/-- Every genuine proper line from `-1` to `1` admits a boundary-fixed
straightening of the full closed disc, with the same increasing clock. -/
theorem exists_canonical_line_straightening
    (G : ℝ → ℂ) (hc : Continuous G) (hi : Function.Injective G)
    (hball : ∀ r, G r ∈ ball (0 : ℂ) 1)
    (hbot : Tendsto G atBot (𝓝 (-1))) (htop : Tendsto G atTop (𝓝 1)) :
    ∃ Φ : AmbientIsotopy (closedBall (0 : ℂ) 1),
      (∀ s : I, ∀ u : closedBall (0 : ℂ) 1,
        ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (s, u) = u) ∧
      (∀ t : I, ∀ _ht : t ∈ Ioo (0 : I) 1,
        (Φ.finalHomeomorph ⟨G (canonicalCrosscutClock t),
          ball_subset_closedBall (hball _)⟩ : ℂ) = canonicalDiscDiameter t) := by
  obtain ⟨α, hαi, hαparam, hαrange⟩ :=
    exists_canonical_crosscut_of_line G hc hi hball hbot htop
  obtain ⟨Φ, hfix, htrack⟩ := TauCeti.exists_ambientIsotopy_closedBall_crosscut_rel_boundary
    α.continuous hαi canonicalDiscDiameter_continuous canonicalDiscDiameter_injective
    (by simp [canonicalDiscDiameter]) (by norm_num [canonicalDiscDiameter])
    (by simp) (by simp)
    (by
      rintro z ⟨t, ht, rfl⟩
      rw [hαparam t ht]
      exact hball _)
    (by rintro z ⟨t, ht, rfl⟩; exact canonicalDiscDiameter_interior t ht)
  refine ⟨Φ, fun s u hu => hfix s u (mem_sphere_zero_iff_norm.mpr hu), ?_⟩
  intro t ht
  have hαmem : α t ∈ closedBall (0 : ℂ) 1 := by
    rw [hαparam t ht]
    exact ball_subset_closedBall (hball _)
  have hh := htrack t hαmem
  simpa only [hαparam t ht] using hh

end LowDimensionalTopology.Geometry.Teichmuller
