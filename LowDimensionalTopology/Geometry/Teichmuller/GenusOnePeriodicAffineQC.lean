module

public import LowDimensionalTopology.External.LiZhongQC.Lemmas.LowGenusQC
public import LowDimensionalTopology.External.LiZhongQC.Ch05.S21_UniversalTeichmuller
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Quasiconformal linear parts of lattice-periodic plane homeomorphisms

A plane homeomorphism cannot remain a bounded distance from a singular real
linear map: a kernel line would lie in the bounded inverse image of a compact
ball. For a lift with lattice-periodic affine error, this supplies injectivity
of the linear part without a separate determinant or injectivity assumption.
Conformal rescaling then retains the original quasiconformal bound.

The periodic error bound and injective quasiconformal limit theorem reuse
Wu Xiaobin's Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open LiZhongQC

/-- A real linear map at uniformly bounded distance from a plane homeomorphism
is injective. No quasiconformal or orientation assumption is needed. -/
theorem linearPart_injective_of_bounded_error
    (F : ℂ ≃ₜ ℂ) (A : ℂ →ₗ[ℝ] ℂ)
    (hbounded : ∃ M : ℝ, ∀ z : ℂ, ‖F z - A z‖ ≤ M) :
    Function.Injective A := by
  obtain ⟨M, hM⟩ := hbounded
  have hcompact : IsCompact (F ⁻¹' Metric.closedBall 0 M) :=
    F.isCompact_preimage.mpr (isCompact_closedBall 0 M)
  obtain ⟨B, hBpos, hB⟩ := hcompact.isBounded.exists_pos_norm_le
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  by_contra hzne
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  let t : ℝ := (B + 1) / ‖z‖
  have ht : 0 < t := div_pos (by linarith) hzpos
  have hnorm : ‖t • z‖ = B + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact div_mul_cancel₀ _ hzpos.ne'
  have hmem : t • z ∈ F ⁻¹' Metric.closedBall 0 M := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    simpa only [map_smul, hz, smul_zero, sub_zero] using hM (t • z)
  have h := hB (t • z) hmem
  rw [hnorm] at h
  linarith

/-- The linear period displacement of an equivariant plane homeomorphism is
injective, since its continuous periodic error is uniformly bounded. -/
theorem periodic_affine_part_injective
    (L : PeriodPair) (F : ℂ ≃ₜ ℂ) (A : ℂ →ₗ[ℝ] ℂ)
    (hperiod : ∀ z l : ℂ, l ∈ L.lattice → F (z + l) = F z + A l) :
    Function.Injective A := by
  apply linearPart_injective_of_bounded_error F A
  apply s24q_lg_bounded (L := L) (F.continuous.sub A.continuous_of_finiteDimensional)
  intro z l hl
  change F (z + l) - A (z + l) = F z - A z
  simp only [hperiod z l hl, map_add]
  abel

/-- Conformal rescaling preserves the supplied QC bound for the injective
real linear period displacement of the same equivariant plane lift. -/
theorem periodic_affine_part_isKQC_of_injective
    (L : PeriodPair) (F : ℂ ≃ₜ ℂ) (A : ℂ →ₗ[ℝ] ℂ)
    (hA : Function.Injective A)
    (hperiod : ∀ z l : ℂ, l ∈ L.lattice → F (z + l) = F z + A l)
    {K : ℝ} (hF : IsKQC F univ K) : IsKQC A univ K := by
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  obtain ⟨M, hM⟩ := s24q_lg_bounded (L := L) (F.continuous.sub hAc) (by
    intro z l hl
    change F (z + l) - A (z + l) = F z - A z
    simp only [hperiod z l hl, map_add]
    abel)
  let r : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hr : ∀ n, 0 < r n := fun n => by dsimp only [r]; positivity
  have hrc : ∀ n, (r n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (hr n).ne'
  let Fn : ℕ → ℂ → ℂ := fun n z => (r n : ℂ)⁻¹ * F ((r n : ℂ) * z)
  have hFn : ∀ n, IsKQC (Fn n) univ K := by
    intro n
    have ht := (td_affine_comp hF (by simp only [image_univ, F.range_coe])
      (α := (r n : ℂ)) (γ := (r n : ℂ)⁻¹) 0 0 (hrc n) (inv_ne_zero (hrc n))).1
    simpa only [add_zero] using ht
  have hbound : ∀ n z, ‖Fn n z - A z‖ ≤ M / r n := by
    intro n z
    have hscale : A ((r n : ℂ) * z) = (r n : ℂ) * A z := by
      simpa only [Complex.real_smul] using A.map_smul (r n) z
    have heq : Fn n z - A z =
        (r n : ℂ)⁻¹ * (F ((r n : ℂ) * z) - A ((r n : ℂ) * z)) := by
      rw [hscale, mul_sub, ← mul_assoc, inv_mul_cancel₀ (hrc n), one_mul]
    rw [heq, norm_mul, norm_inv, Complex.norm_of_nonneg (hr n).le, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (hM ((r n : ℂ) * z)) (inv_nonneg.mpr (hr n).le)).trans_eq
      (mul_comm _ _)
  have hlim : TendstoUniformly Fn (fun z => A z) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have ht : Tendsto (fun n => M / r n) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := M)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [mul_zero, mul_one_div, r] using h
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro z
    rw [dist_comm, dist_eq_norm]
    exact (hbound n z).trans_lt hn
  exact LiZhongQC.UniversalTeichmuller.ut2_limit_isKQC isOpen_univ hFn
    hlim.tendstoLocallyUniformly.tendstoLocallyUniformlyOn hA.injOn

/-- The actual period displacement retains the original plane QC constant.
Its injectivity follows from the homeomorphism and period law themselves. -/
theorem periodic_affine_part_isKQC
    (L : PeriodPair) (F : ℂ ≃ₜ ℂ) (A : ℂ →ₗ[ℝ] ℂ)
    (hperiod : ∀ z l : ℂ, l ∈ L.lattice → F (z + l) = F z + A l)
    {K : ℝ} (hF : IsKQC F univ K) : IsKQC A univ K := by
  exact periodic_affine_part_isKQC_of_injective L F A
    (periodic_affine_part_injective L F A hperiod) hperiod hF

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
