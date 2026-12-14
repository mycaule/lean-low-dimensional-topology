module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodicAffineQC

/-!
# The original torus period map retains the supplied QC bound

The equivariant plane lift differs from its real-linear period map by a
bounded periodic function. The actual conformal rescalings `F((n+1)z)/(n+1)`
therefore converge uniformly to that same period map. The proved QC limit
theorem keeps the original constant `K`.

The bounded periodic error, conformal composition and QC limit interfaces
are Wu Xiaobin's Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open LiZhongQC

/-- The positive linear period displacement of the given equivariant plane
homeomorphism has no greater QC distortion than that original lift. -/
theorem periodMap_isKQC_of_lift
    (L : PeriodPair) (F : ℂ ≃ₜ ℂ) (A : ℂ →ₗ[ℝ] ℂ)
    (hdet : 0 < LinearMap.det A)
    (hperiod : ∀ z l : ℂ, l ∈ L.lattice → F (z + l) = F z + A l)
    {K : ℝ} (hF : IsKQC F univ K) : IsKQC A univ K := by
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    exact hdet.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  exact periodic_affine_part_isKQC_of_injective L F A hinj hperiod hF

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
