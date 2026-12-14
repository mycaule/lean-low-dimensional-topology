module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerMaps

/-! Actual axis maps form a multiplicative family, with their quadratic differentials retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u v w
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {Z : Type w} [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- A homeomorphism's local expression preserves the centered neighborhood filters. -/
theorem localMapExpr_tendsto_center (f : X ≃ₜ Y) (p : X) :
    Tendsto (localMapExpr f p) (𝓝 (chartAt ℂ p p)) (𝓝 (chartAt ℂ (f p) (f p))) := by
  obtain ⟨hz, hcen⟩ := s23_h_center f p
  have hback : ContinuousAt (fun z => f ((chartAt ℂ p).symm z)) (chartAt ℂ p p) :=
    f.continuous.continuousAt.comp (f := (chartAt ℂ p).symm)
      ((chartAt ℂ p).continuousAt_symm hz.1)
  have hfc : ContinuousAt (localMapExpr f p) (chartAt ℂ p p) :=
    ((chartAt ℂ (f p)).continuousAt hz.2).comp
      (f := fun z => f ((chartAt ℂ p).symm z)) hback
  simpa only [hcen] using hfc.tendsto

/-- Local expressions of actual homeomorphisms compose as germs. -/
theorem localMapExpr_trans_germ (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (p : X) :
    localMapExpr (f.trans g) p =ᶠ[𝓝 (chartAt ℂ p p)]
      localMapExpr g (f p) ∘ localMapExpr f p := by
  filter_upwards [(s23_localMapDomain_isOpen f.continuous p).mem_nhds (s23_h_center f p).1]
    with z hz
  change chartAt ℂ (g (f p)) (g (f ((chartAt ℂ p).symm z))) =
    chartAt ℂ (g (f p)) (g ((chartAt ℂ (f p)).symm
      (chartAt ℂ (f p) (f ((chartAt ℂ p).symm z)))))
  rw [(chartAt ℂ (f p)).left_inv hz.2]

theorem IsAxisTeichmullerMap.trans [IsManifold 𝓘(ℂ) ω X]
    [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    {s : Z → ℂ → ℂ} {K L : ℝ}
    (hf : IsAxisTeichmullerMap f q r K) (hg : IsAxisTeichmullerMap g r s L) :
    IsAxisTeichmullerMap (f.trans g) q s (L * K) := by
  obtain ⟨Kf, hKf⟩ := hf.qc
  obtain ⟨Kg, hKg⟩ := hg.qc
  refine ⟨⟨Kf * Kg, (eq23_4 hKf hKg).1⟩, hf.initial, hf.initial_ne, hg.terminal,
    hg.terminal_ne, mul_pos hg.factor_pos hf.factor_pos,
    fun p => (hf.regular_iff p).trans (hg.regular_iff (f p)),
    fun p n => (hf.zero_iff p n).trans (hg.zero_iff (f p) n), ?_⟩
  intro p hp
  obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular p hp
  obtain ⟨C, hC, hrel'⟩ := hg.anyInitialNaturalParameter (f p) ((hf.regular_iff p).mp hp) hB
  refine ⟨A, C, hA, hC, ?_⟩
  filter_upwards [hrel, (localMapExpr_tendsto_center f p).eventually hrel',
    localMapExpr_trans_germ f g p] with z hz hz' heq
  rw [heq]
  change C (localMapExpr g (f p) (localMapExpr f p z)) = axisStretch (L * K) (A z)
  rw [hz', hz, axisStretch_mul]

theorem IsAxisTeichmullerMap.symm
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    (hf : IsAxisTeichmullerMap f q r K) :
    IsAxisTeichmullerMap f.symm r q K⁻¹ := by
  obtain ⟨Kf, hKf⟩ := hf.qc
  refine ⟨⟨Kf, s29_m_isKQCRS_symm hKf⟩, hf.terminal, hf.terminal_ne,
    hf.initial, hf.initial_ne, inv_pos.mpr hf.factor_pos, ?_, ?_, ?_⟩
  · intro p
    simpa only [f.apply_symm_apply] using (hf.regular_iff (f.symm p)).symm
  · intro p n
    simpa only [f.apply_symm_apply] using (hf.zero_iff (f.symm p) n).symm
  · intro p hp
    have hpr : IsRegularPoint q (f.symm p) := by
      apply (hf.regular_iff (f.symm p)).mpr
      simpa only [f.apply_symm_apply] using hp
    obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular (f.symm p) hpr
    rw [f.apply_symm_apply] at hB
    refine ⟨B, A, hB, hA, ?_⟩
    obtain ⟨hTend, hcancel⟩ := utm_x1_localMapExpr_symm f p
    filter_upwards [hTend.eventually hrel, hcancel] with z hz hc
    rw [hc] at hz
    rw [hz, axisStretch_inv hf.factor_pos.ne']

/-- Rotating natural coordinates exchanges a factor and its reciprocal. -/
theorem IsAxisTeichmullerMap.rotate
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    (hf : IsAxisTeichmullerMap f q r K) :
    IsAxisTeichmullerMap f (I ^ 2 • q) ((I / (K : ℂ)) ^ 2 • r) K⁻¹ := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hf.factor_pos.ne'
  have hc : I / (K : ℂ) ≠ 0 := div_ne_zero I_ne_zero hKc
  have hci : I ^ 2 ≠ 0 := pow_ne_zero 2 I_ne_zero
  have hct : (I / (K : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  refine ⟨hf.qc, (holQuadDiffSubmodule X).smul_mem _ hf.initial,
    smul_ne_zero hci hf.initial_ne, (holQuadDiffSubmodule Y).smul_mem _ hf.terminal,
    smul_ne_zero hct hf.terminal_ne, inv_pos.mpr hf.factor_pos, ?_, ?_, ?_⟩
  · intro p
    exact (s26_isRegularPoint_smul hci p).trans
      ((hf.regular_iff p).trans (s26_isRegularPoint_smul hct (f p)).symm)
  · intro p n
    exact (s26_isZeroOfOrder_smul hci p n).trans
      ((hf.zero_iff p n).trans (s26_isZeroOfOrder_smul hct (f p) n).symm)
  · intro p hp
    obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular p ((s26_isRegularPoint_smul hci p).mp hp)
    refine ⟨fun z => I * A z, fun z => I / (K : ℂ) * B z,
      naturalParameter_mul hA I_ne_zero, naturalParameter_mul hB hc, ?_⟩
    filter_upwards [hrel] with z hz
    rw [hz, axisStretch_rotate hf.factor_pos.ne']

/-- Every expanding axis map is a Teichmüller map in the imported normalization. -/
theorem IsAxisTeichmullerMap.to_teichmuller
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    (hf : IsAxisTeichmullerMap f q r K) (hK : 1 ≤ K) :
    IsTeichmullerMap f q r ((K - 1) / (K + 1)) := by
  have hden : 0 < K + 1 := by linarith
  have hk0 : 0 ≤ (K - 1) / (K + 1) := div_nonneg (sub_nonneg.mpr hK) hden.le
  have hk1 : (K - 1) / (K + 1) < 1 := (div_lt_one hden).mpr (by linarith)
  have hratio : (1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)) = K := by
    field_simp
    ring
  refine ⟨hf.qc, hf.initial, hf.initial_ne, hf.terminal, hk0, hk1, ?_,
    fun p n hp => (hf.zero_iff p n).mp hp⟩
  intro p hp
  obtain ⟨A, B, hA, hB, hrel⟩ := hf.regular p hp
  refine ⟨(hf.regular_iff p).mp hp, A, B, hA, hB, ?_⟩
  filter_upwards [hrel] with z hz
  rw [teichStretch_eq_axisStretch hk1, hratio]
  exact hz

end LowDimensionalTopology.Geometry.Teichmuller
