/-
The cutoff construction reuses the project's SmoothLocalCutoff, adapted from
Wu Xiaobin's Li-Zhong-QC-formalization, commit
1c0d5473c020b66ed5106331a38a61536760b9b2.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch02.S13_Representation

/-!
# Compact localization near a prescribed closed domain

A smooth cutoff preserves a C1 function and its actual real derivative near
the given compact set. The localized function is globally C1 with compact
support, so the compact Cauchy–Pompeiu identity applies to the same function.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- A function that is C1 near a compact set has a compact C1 localization
agreeing on an actual neighborhood of every point of that set. -/
theorem exists_compact_contDiff_eq_near {K U : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    ∃ F : ℂ → ℂ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (modelWithCornersSelf ℝ ℂ) (n := ⊤) hK.isClosed hKL
  have hχsmooth : ContDiff ℝ ∞ (⇑χ) := contMDiff_iff_contDiff.1 χ.contMDiff
  let χC : ℂ → ℂ := fun z => (χ z : ℂ)
  have hχC : ContDiff ℝ 1 χC :=
    (Complex.ofRealCLM.contDiff.comp hχsmooth).of_le (by simp)
  have hsupp : Function.support χC ⊆ L := by
    intro z hz
    by_contra hzL
    exact hz (by simp only [χC, hχ0 z hzL, Complex.ofReal_zero])
  have htsupp : tsupport χC ⊆ L := closure_minimal hsupp hL.isClosed
  have hcχ : HasCompactSupport χC :=
    hL.of_isClosed_subset (isClosed_tsupport _) htsupp
  let F : ℂ → ℂ := fun z => χC z * f z
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χC
    · exact hχC.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hLU (htsupp hx))))
    · have heq : F =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport χC).isOpen_compl.mem_nhds hx] with z hz
        change χC z * f z = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨F, hF, hcχ.mul_right, ?_⟩
  intro x hx
  filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with z hz
  simp only [F, χC, hz, Complex.ofReal_one, one_mul]

/-- Compact support of the original function also controls both actual
Wirtinger derivatives. -/
theorem finiteBoundary_wirtinger_compactSupport {f : ℂ → ℂ}
    (hc : HasCompactSupport f) :
    HasCompactSupport (LiZhongQC.dzbar f) ∧ HasCompactSupport (LiZhongQC.dz f) := by
  constructor
  · refine HasCompactSupport.intro hc.isCompact ?_
    intro z hz
    simp [LiZhongQC.dzbar, fderiv_of_notMem_tsupport ℝ hz]
  · refine HasCompactSupport.intro hc.isCompact ?_
    intro z hz
    simp [LiZhongQC.dz, fderiv_of_notMem_tsupport ℝ hz]

end LowDimensionalTopology.Geometry.Quasiconformal
