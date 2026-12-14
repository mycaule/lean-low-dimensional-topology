module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreGeneratingPeriods
public import LowDimensionalTopology.Geometry.Surfaces.LegendreNonzeroDifferential
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S22_RiemannSurfaces
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Real independence of the two genuine generating Legendre periods. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped OnePoint Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

private theorem imaginary_conjugate_real_zero (z : ℂ) :
    (Complex.I * starRingEnd ℂ z * z).re = 0 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- A nonzero prescribed differential prevents all its periods from lying
in any real line in the complex plane. -/
theorem legendre_generating_periods_no_real_line {l : LegendreParameter}
    (D : OriginalLegendreRealization l)
    (a b : Path (∞ : LegendreCompactCurve l) ∞)
    (hgen : Subgroup.closure
      ({FundamentalGroup.fromPath ⟦a⟧, FundamentalGroup.fromPath ⟦b⟧} :
        Set (FundamentalGroup (LegendreCompactCurve l) ∞)) = ⊤)
    (c : ℂ) (hc : c ≠ 0)
    (ha : (c * legendrePathIntegral D a).re = 0)
    (hb : (c * legendrePathIntegral D b).re = 0) : False := by
  let := D.surface.t2Space
  let := D.surface.compactSpace
  let := D.surface.connectedSpace
  let := D.surface.toRiemannAtlas.toChartedSpace
  let := D.surface.toRiemannAtlas.isManifold
  let χ : ℂ →+ ℝ :=
    { toFun := fun z => (c * z).re
      map_zero' := by simp
      map_add' := by intro x y; simp only [mul_add, Complex.add_re] }
  have hχa : χ (legendrePathIntegral D a) = 0 := ha
  have hχb : χ (legendrePathIntegral D b) = 0 := hb
  have hall (p : Path (∞ : LegendreCompactCurve l) ∞) :
      (c * legendrePathIntegral D p).re = 0 := by
    have hmem : legendrePathIntegral D p ∈ legendrePeriods D :=
      ⟨Additive.ofMul (FundamentalGroup.fromPath ⟦p⟧), legendrePeriodHom_apply_loop D p⟩
    rw [legendrePeriods_eq_two_generator_span D a b hgen, AddSubgroup.mem_sup] at hmem
    obtain ⟨u, ⟨m, rfl⟩, v, ⟨n, rfl⟩, h⟩ := hmem
    change χ (legendrePathIntegral D p) = 0
    rw [← h, map_add, map_zsmul, map_zsmul, hχa, hχb, smul_zero, smul_zero, add_zero]
  have hz : c • D.form = 0 := LiZhongQC.k22rr_pi_form_zero_of_real_periods
    (c • D.form) (∞ : LegendreCompactCurve l) (by
      intro p
      rw [LiZhongQC.k22rr_pathPrimValue_smul, smul_eq_mul]
      exact hall p)
  exact D.form_ne_zero ((smul_eq_zero.mp hz).resolve_left hc)

/-- Any pair of actual loops generating the based fundamental group gives
two real linearly independent original Legendre periods. -/
theorem legendre_generating_periods_linearIndependent {l : LegendreParameter}
    (D : OriginalLegendreRealization l)
    (a b : Path (∞ : LegendreCompactCurve l) ∞)
    (hgen : Subgroup.closure
      ({FundamentalGroup.fromPath ⟦a⟧, FundamentalGroup.fromPath ⟦b⟧} :
        Set (FundamentalGroup (LegendreCompactCurve l) ∞)) = ⊤) :
    LinearIndependent ℝ ![legendrePathIntegral D a, legendrePathIntegral D b] := by
  have hno := legendre_generating_periods_no_real_line D a b hgen
  have hb : legendrePathIntegral D b ≠ 0 := by
    intro hb
    by_cases ha : legendrePathIntegral D a = 0
    · exact hno 1 one_ne_zero (by rw [ha]; simp) (by rw [hb]; simp)
    · exact hno (Complex.I * starRingEnd ℂ (legendrePathIntegral D a))
        (mul_ne_zero Complex.I_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr ha))
        (imaginary_conjugate_real_zero _) (by rw [hb]; simp)
  apply linearIndependent_fin2.mpr
  refine ⟨hb, ?_⟩
  intro r hr
  change r • legendrePathIntegral D b = legendrePathIntegral D a at hr
  apply hno (Complex.I * starRingEnd ℂ (legendrePathIntegral D b))
    (mul_ne_zero Complex.I_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hb))
  · rw [← hr, mul_smul_comm]
    rw [Complex.smul_re, imaginary_conjugate_real_zero, smul_zero]
  · exact imaginary_conjugate_real_zero _

/-- The original elliptic integral admits two generating cycles with
real linearly independent periods and the exact integer-combination law. -/
theorem exists_originalLegendre_independent_generating_periods (l : LegendreParameter) :
    let h := originalLegendreAlgebraicRealization_proved
    ∃ a b : Path (∞ : LegendreCompactCurve l) ∞,
      Subgroup.closure ({FundamentalGroup.fromPath ⟦a⟧, FundamentalGroup.fromPath ⟦b⟧} :
        Set (FundamentalGroup (LegendreCompactCurve l) ∞)) = ⊤ ∧
      LinearIndependent ℝ ![originalEllipticIntegral h l a, originalEllipticIntegral h l b] ∧
      ∀ z : ℂ, z ∈ originalEllipticPeriods h l ↔
        ∃ m n : ℤ, m • originalEllipticIntegral h l a + n • originalEllipticIntegral h l b = z := by
  obtain ⟨a, b, hgen, hspan⟩ := exists_originalLegendre_generating_periods l
  exact ⟨a, b, hgen, legendre_generating_periods_linearIndependent
    (originalLegendreRealization originalLegendreAlgebraicRealization_proved l) a b hgen, hspan⟩

end LowDimensionalTopology.Geometry.Surfaces
