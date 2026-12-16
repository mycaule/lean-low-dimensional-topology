module

public import LowDimensionalTopology.Geometry.Quasiconformal.RealDirectionalHilbert
public import LowDimensionalTopology.Geometry.Quasiconformal.HilbertLpOperator

/-!
# Circular and directional Hilbert transforms

The Riesz estimate, circular estimate and factorization are recorded as
propositions with their exact operators and constants.
Importing them supplies no proofs or axioms.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Complex
open scoped ENNReal ContDiff

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- The full real-line Riesz assertion with one specified family of constants.
The notes' proof is incomplete. Complex tests include the real-valued case
via the usual embedding. The principal-value convergence is explicit. -/
def RealHilbertEstimate (A : ℝ → ℝ) : Prop :=
  ContinuousOn A (Ici 2) ∧ A 2 = 1 ∧
    ∀ (p : ℝ), 2 ≤ p → ∀ (φ : ℝ → ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        (∀ ξ : ℝ, HasRealHilbertPrincipalValue φ ξ) ∧
        MemLp (realHilbertTransform φ) (ENNReal.ofReal p) (volume : Measure ℝ) ∧
        (eLpNorm (realHilbertTransform φ) (ENNReal.ofReal p)
          (volume : Measure ℝ)).toReal ≤
          A p * (eLpNorm φ (ENNReal.ofReal p) (volume : Measure ℝ)).toReal

/-- An actual Lp continuous-linear operator extends the literal directional
average on every smooth compact test. Input Lp membership is derived from
the test's continuity and compact support. -/
def IsCircularHilbertLpExtension (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (S : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ)) : Prop :=
  ∀ (φ : ℂ → ℂ)
      (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
      (hcompact : HasCompactSupport φ),
    (S ((hφ.continuous.memLp_of_hasCompactSupport hcompact).toLp φ) : ℂ → ℂ)
      =ᵐ[volume] circularHilbertTransform φ

end LowDimensionalTopology.Geometry.Quasiconformal
