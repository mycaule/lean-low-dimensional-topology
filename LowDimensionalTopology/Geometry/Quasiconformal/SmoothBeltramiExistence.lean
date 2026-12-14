module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothCompactBeltramiRegularity
public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothLocalBeltramiSolution

/-!
# Smooth Beltrami homeomorphisms

The existing C1 solution construction and the proved scalar elliptic
regularity theorem give smooth homeomorphisms with smooth inverses. The
local result retains the original coefficient throughout its actual domain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set LiZhongQC

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- Every smooth compact coefficient with a strict uniform bound has a
smooth plane homeomorphism solving its equation everywhere, with a smooth
inverse and positive real Jacobian. -/
theorem exists_smooth_beltrami_homeomorph
    {μ : ℂ → ℂ} {k : ℝ} (hk : k < 1)
    (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hμc : HasCompactSupport μ) (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ e : ℂ ≃ₜ ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e : ℂ → ℂ) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e.symm : ℂ → ℂ) ∧
      (∀ z, dzbar (e : ℂ → ℂ) z = μ z * dz (e : ℂ → ℂ) z) ∧
      ∀ z, 0 < jacobian (e : ℂ → ℂ) z :=
  exists_smooth_beltrami_homeomorph_of_regularity
    smoothCompactBeltramiRegularity hk hμs hμc hbound

/-- A smooth coefficient on an open domain has a smooth plane
homeomorphism solving the original equation near each point where the
coefficient has norm less than one. Its inverse is smooth and its Jacobian
is positive everywhere. -/
theorem exists_smooth_local_beltrami_homeomorph
    {μ : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hμ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ U) (hsmall : ‖μ z₀‖ < 1) :
    ∃ (V : Set ℂ) (e : ℂ ≃ₜ ℂ),
      IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e : ℂ → ℂ) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e.symm : ℂ → ℂ) ∧
      (∀ z ∈ V, dzbar (e : ℂ → ℂ) z = μ z * dz (e : ℂ → ℂ) z) ∧
      ∀ z, 0 < jacobian (e : ℂ → ℂ) z :=
  exists_smooth_local_beltrami_homeomorph_of_regularity
    smoothCompactBeltramiRegularity hU hz₀ hμ hsmall

end LowDimensionalTopology.Geometry.Quasiconformal
