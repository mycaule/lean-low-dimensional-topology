module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicCompactKernelBound
public import LowDimensionalTopology.Geometry.Teichmuller.SourceCompactFundamentalDomain

/-! # A compact kernel bound from the original closed covering

The original cover supplies the compact genuine fundamental domain for its
same full matrix group. The finite harmonic coefficients and their actual
normalized solutions are unchanged. This is a uniform norm-integral bound;
the exact WP representation and parameter regularity of spatial derivatives
remain separate statements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Metric
open scoped UpperHalfPlane ENNReal ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC TakhtajanTeo

/-- A genuine compact integration domain and the corresponding uniform
full-inner-domain kernel bound follow from the original closed surface.
Compactness of a domain is a conclusion, not an additional premise. -/
theorem exists_sourceCompactFundamentalDomainH_finiteHarmonicKernel_bound
    {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {d : ℕ} (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ F : Set ℂ, IsFundamentalDomainH Γ F ∧ IsCompact F ∧
      ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, ρ < r → ∀ j k : Fin d,
        ∃ M : ℝ≥0∞, M < ∞ ∧
          ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ,
            let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
            ∫⁻ x in F ×ˢ upperHalf,
              ‖conj (a k x.1) * (a j x.2 *
                (dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2) ^ 2)‖ₑ ≤ M := by
  obtain ⟨F, hFD, hF⟩ := exists_sourceCompactFundamentalDomainH R hΓ hp
  obtain ⟨r, hr, hbound⟩ := finiteHarmonicComplexCoefficient_compact_weighted_kernel_bound a φ ha
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  refine ⟨F, hFD, hF, r, hr, ?_⟩
  intro ρ hρ j k
  apply hbound F hF hFD.1 ρ hρ (fun s => conj (a k s)) (a j) (C k) (C j)
  · intro s hs
    rw [Complex.norm_conj]
    exact hC k s (hFD.1 hs)
  · exact hC j

end LowDimensionalTopology.Geometry.Teichmuller
