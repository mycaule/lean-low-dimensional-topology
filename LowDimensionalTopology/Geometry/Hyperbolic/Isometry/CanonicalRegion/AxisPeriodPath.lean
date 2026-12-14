module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegions.CanonicalGeometry
public import Mathlib.Topology.Connected.PathConnected

/-! The true hyperbolic period joins every off-axis point to its image
inside the same canonical strip, along an actual continuous dilation path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The original hyperbolic transformation preserves each side component of
its punctured canonical strip, witnessed by a genuine path with fixed displacement. -/
theorem hHyperbolic_canonicalStrip_joined_period
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (u : ℍ) (hu : u ∈ hCanonicalRegion A)
    (huL : u ∉ (hHyperbolicAxis A hA ht).carrier) :
    JoinedIn (hCanonicalRegion A \ (hHyperbolicAxis A hA ht).carrier) u (A • u) := by
  obtain ⟨s, k, hk, _hk1, hL, _hT, hact⟩ := hHyperbolicAxis_normalizer A hA ht
  let d (t : I) : ℝ := (1 - (t : ℝ)) + (t : ℝ) * k
  have hd (t : I) : 0 < d t := by
    dsimp only [d]
    have h0 := t.property.1
    have h1 := t.property.2
    by_cases hzero : (t : ℝ) = 0
    · simp [hzero]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1)
        (mul_pos (lt_of_le_of_ne h0 (Ne.symm hzero)) hk)
  let W (t : I) : ℍ := verticalDilationSL (d t) (hd t) • (s • u)
  have hW : Continuous W := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : I => ((W t : ℍ) : ℂ))
    simp only [W, verticalDilationSL_coe]
    dsimp only [d]
    fun_prop
  have hW0 : W 0 = s • u := by
    apply UpperHalfPlane.ext
    simp [W, verticalDilationSL_coe, d]
  have hW1 : W 1 = verticalDilationSL k hk • (s • u) := by
    apply UpperHalfPlane.ext
    simp [W, verticalDilationSL_coe, d]
  let γ : Path u (A • u) :=
    { toFun := fun t => s⁻¹ • W t
      continuous_toFun := (isometry_smul ℍ s⁻¹).continuous.comp hW
      source' := by rw [hW0, inv_smul_smul]
      target' := by rw [hW1, ← hact]; simp only [mul_smul, inv_smul_smul] }
  have hsγ (t : I) : s • γ t = W t := smul_inv_smul s (W t)
  have hdist (w : ℍ) : dist w (A • w) =
      dist (s • w) (verticalDilationSL k hk • (s • w)) := by
    rw [← hact]
    simp only [mul_smul, inv_smul_smul]
    exact ((isometry_smul ℍ s).dist_eq w (A • w)).symm
  have hcomm (t : I) :
      verticalDilationSL k hk • W t = verticalDilationSL (d t) (hd t) •
        (verticalDilationSL k hk • (s • u)) := by
    apply UpperHalfPlane.ext
    simp only [W, verticalDilationSL_coe]
    ring
  have hsame (t : I) : dist (γ t) (A • γ t) = dist u (A • u) := by
    rw [hdist, hsγ, hcomm]
    exact ((isometry_smul ℍ (verticalDilationSL (d t) (hd t))).dist_eq _ _).trans (hdist u).symm
  refine ⟨γ, ?_⟩
  intro t
  constructor
  · have htr : Matrix.trace A.val ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
    rw [hCanonicalRegion_of_trace_ne_zero A htr] at hu ⊢
    change Real.sinh (dist (γ t) (A • γ t) / 2) < _
    rw [hsame]
    exact hu
  · rw [hL] at huL ⊢
    change (s • γ t).re ≠ 0
    rw [hsγ, verticalDilationSL_re]
    exact mul_ne_zero (hd t).ne' huL

end LowDimensionalTopology.Geometry.Hyperbolic
