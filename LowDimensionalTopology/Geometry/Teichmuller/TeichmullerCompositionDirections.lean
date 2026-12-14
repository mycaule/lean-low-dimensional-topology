module

public import LowDimensionalTopology.Geometry.Teichmuller.BeltramiDiskEquality
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticDifferentialDirections

/-! An extremal product with maximal dilatation fixes the initial direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X Y Z : Type u}
  [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem norm_teichmullerBeltrami_of_ne {q : X → ℂ → ℂ} {k : ℝ}
    (hk : 0 ≤ k) (x : X) (z : ℂ) (hq : q x z ≠ 0) :
    ‖teichmullerBeltrami k q x z‖ = k := by
  simp only [teichmullerBeltrami, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hk, norm_conj, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_div_cancel_right₀ k (norm_ne_zero_iff.mpr hq)

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem teichmullerBeltrami_normalized {q : X → ℂ → ℂ} {k : ℝ}
    (hk : k ≠ 0) (x : X) (z : ℂ) (hq : q x z ≠ 0) :
    teichmullerBeltrami k q x z / (k : ℂ) = teichmullerBeltrami 1 q x z := by
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hqc : (‖q x z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hq
  unfold teichmullerBeltrami
  push_cast
  field_simp

/-- The composition germ identity is valid at every point of the first local domain. -/
theorem localMapExpr_trans_germ_at (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (x : X)
    {z : ℂ} (hz : z ∈ localMapDomain f x) :
    localMapExpr (f.trans g) x =ᶠ[𝓝 z] localMapExpr g (f x) ∘ localMapExpr f x := by
  filter_upwards [(s23_localMapDomain_isOpen f.continuous x).mem_nhds hz] with w hw
  change chartAt ℂ (g (f x)) (g (f ((chartAt ℂ x).symm w))) =
    chartAt ℂ (g (f x)) (g ((chartAt ℂ (f x)).symm
      (chartAt ℂ (f x) (f ((chartAt ℂ x).symm w)))))
  rw [(chartAt ℂ (f x)).left_inv hw.2]

/-- On the regular locus, equality of the product stretch forces the initial
differential of the product to have the first map's direction. -/
theorem teichmullerComposition_ratio_pos
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z}
    {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    {s : Y → ℂ → ℂ} {v : Z → ℂ → ℂ}
    {w : X → ℂ → ℂ} {zeta : Z → ℂ → ℂ} {a b c : ℝ}
    (hf : IsTeichmullerMap f q r a) (hg : IsTeichmullerMap g s v b)
    (hh : IsTeichmullerMap (f.trans g) w zeta c)
    (ha : 0 < a) (hb : 0 < b) (hc : c = (a + b) / (1 + a * b))
    (x : X) {z : ℂ} (hzf : z ∈ localMapDomain f x)
    (hzg : localMapExpr f x z ∈ localMapDomain g (f x))
    (hzh : z ∈ localMapDomain (f.trans g) x)
    (hq : q x z ≠ 0) (hs : s (f x) (localMapExpr f x z) ≠ 0) (hw : w x z ≠ 0) :
    (w x z / q x z).im = 0 ∧ 0 < (w x z / q x z).re := by
  have hcf : dz (localMapExpr f x) z ≠ 0 := (s29_e_local hf x hzf hq).1
  have hcg : dz (localMapExpr g (f x)) (localMapExpr f x z) ≠ 0 :=
    (s29_e_local hg (f x) hzg hs).1
  have hdf : DifferentiableAt ℝ (localMapExpr f x) z := by
    by_contra hnd
    exact hcf (by simp [dz, fderiv_zero_of_not_differentiableAt hnd])
  have hdg : DifferentiableAt ℝ (localMapExpr g (f x)) (localMapExpr f x z) := by
    by_contra hnd
    exact hcg (by simp [dz, fderiv_zero_of_not_differentiableAt hnd])
  let A := complexDilatation (localMapExpr f x) z
  let B := complexDilatation (localMapExpr g (f x)) (localMapExpr f x z) *
    (conj (dz (localMapExpr f x) z) / dz (localMapExpr f x) z)
  let H := complexDilatation (localMapExpr (f.trans g) x) z
  have hAn : ‖A‖ = a := by
    rw [show A = teichmullerBeltrami a q x z from (s26b_pointwise hf x hzf hq).1]
    exact norm_teichmullerBeltrami_of_ne hf.k_nonneg x z hq
  have hgn : ‖complexDilatation (localMapExpr g (f x)) (localMapExpr f x z)‖ = b := by
    rw [(s26b_pointwise hg (f x) hzg hs).1]
    exact norm_teichmullerBeltrami_of_ne hg.k_nonneg (f x) _ hs
  have hBn : ‖B‖ = b := by
    simp only [B, norm_mul, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hcf), mul_one, hgn]
  have hHn : ‖H‖ = c := by
    rw [show H = teichmullerBeltrami c w x z from (s26b_pointwise hh x hzh hw).1]
    exact norm_teichmullerBeltrami_of_ne hh.k_nonneg x z hw
  have hcomp : H = (A + B) / (1 + conj A * B) := by
    have hev := localMapExpr_trans_germ_at f g x hzf
    have he : H = complexDilatation (localMapExpr g (f x) ∘ localMapExpr f x) z := by
      simp only [H, complexDilatation, dz, dzbar, hev.fderiv_eq]
    rw [he, eq6_8_complexDilatation_comp hdf hdg hcf hcg]
    · simp only [A, B, mul_assoc]
    · simpa only [← hAn] using hf.k_lt_one
    · simpa only [hgn] using hg.k_lt_one
  have hsharp : ‖(A + B) / (1 + conj A * B)‖ = (‖A‖ + ‖B‖) / (1 + ‖A‖ * ‖B‖) := by
    rw [← hcomp, hAn, hBn, hHn, hc]
  have hdir := beltramiDisk_equality_normalized
    (by simpa only [hAn] using ha) (by simpa only [hAn] using hf.k_lt_one)
    (by simpa only [hBn] using hb) (by simpa only [hBn] using hg.k_lt_one) hsharp
  rw [← hcomp, hAn, hHn] at hdir
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have hunit : teichmullerBeltrami 1 q x z = teichmullerBeltrami 1 w x z := by
    simpa only [A, H, (s26b_pointwise hf x hzf hq).1, (s26b_pointwise hh x hzh hw).1,
      teichmullerBeltrami_normalized ha.ne' x z hq,
      teichmullerBeltrami_normalized hc0 x z hw] using hdir
  exact utm_x1_ratio_pos (by norm_num : (1 : ℝ) ≠ 0) hq hw hunit

/-- A maximal extremal product has a positively proportional initial differential. -/
theorem teichmullerComposition_initial_proportional
    [T2Space X] [ConnectedSpace X] [T2Space Y] [ConnectedSpace Y]
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z}
    {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    {s : Y → ℂ → ℂ} {v : Z → ℂ → ℂ}
    {w : X → ℂ → ℂ} {zeta : Z → ℂ → ℂ} {a b c : ℝ}
    (hf : IsTeichmullerMap f q r a) (hg : IsTeichmullerMap g s v b)
    (hh : IsTeichmullerMap (f.trans g) w zeta c)
    (ha : 0 < a) (hb : 0 < b) (hc : c = (a + b) / (1 + a * b)) :
    ∃ d : ℝ, 0 < d ∧ w = (d : ℂ) • q := by
  obtain ⟨p, hpq, hpw, hps⟩ := exists_common_regular_point f
    hf.initial hf.initial_ne hh.initial hh.initial_ne hg.initial hg.initial_ne
  have hqhol : IsDiffFamily 2 0 q ∧ ∀ x : X, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hf.initial
  have hwhol : IsDiffFamily 2 0 w ∧ ∀ x : X, DifferentiableOn ℂ (w x) (chartAt ℂ x).target := hh.initial
  have hshol : IsDiffFamily 2 0 s ∧ ∀ y : Y, DifferentiableOn ℂ (s y) (chartAt ℂ y).target := hg.initial
  have hpchart : chartAt ℂ p p ∈ (chartAt ℂ p).target :=
    (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have hfpchart : chartAt ℂ (f p) (f p) ∈ (chartAt ℂ (f p)).target :=
    (chartAt ℂ (f p)).map_source (mem_chart_source ℂ (f p))
  have hqcont := ((hqhol.2 p).differentiableAt ((chartAt ℂ p).open_target.mem_nhds hpchart)).continuousAt
  have hwcont := ((hwhol.2 p).differentiableAt ((chartAt ℂ p).open_target.mem_nhds hpchart)).continuousAt
  have hscont := ((hshol.2 (f p)).differentiableAt
    ((chartAt ℂ (f p)).open_target.mem_nhds hfpchart)).continuousAt
  have hDg := (s23_localMapDomain_isOpen g.continuous (f p)).mem_nhds (s23_h_center g (f p)).1
  have hpos : ∀ᶠ z in 𝓝 (chartAt ℂ p p),
      q p z ≠ 0 ∧ (w p z / q p z).im = 0 ∧ 0 < (w p z / q p z).re := by
    filter_upwards [hqcont.eventually_ne hpq, hwcont.eventually_ne hpw,
      (localMapExpr_tendsto_center f p).eventually (hscont.eventually_ne hps),
      (s23_localMapDomain_isOpen f.continuous p).mem_nhds (s23_h_center f p).1,
      (localMapExpr_tendsto_center f p).eventually hDg,
      (s23_localMapDomain_isOpen (f.trans g).continuous p).mem_nhds (s23_h_center (f.trans g) p).1]
      with z hqz hwz hsz hzf hzg hzh
    exact ⟨hqz, teichmullerComposition_ratio_pos hf hg hh ha hb hc p hzf hzg hzh hqz hsz hwz⟩
  obtain ⟨d, hd, hev⟩ := utm_x1_eq_smul_local (chartAt ℂ p).open_target hpchart
    (hqhol.2 p) (hwhol.2 p) (hpos.filter_mono nhdsWithin_le_nhds)
  exact ⟨d, hd, holQuadDiff_eq_smul_of_chart_germ hf.initial hh.initial p (d : ℂ) hev⟩

end LowDimensionalTopology.Geometry.Teichmuller
