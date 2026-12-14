module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernels

/-!
# The two original same-half six-factor kernel definitions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel

/-- The second literal six-factor term, retaining both same-half-plane factors. -/
def sameHalfSixSecond (ζ z : ℍ) (η ξ ρ σ : ℂ) : ℂ :=
  cauchySquare ρ η * cauchySquare z (conj σ) * cauchySquare (conj (z : ℂ)) ρ *
    cauchySquare (conj σ) (conj ξ) * cauchySquare (conj (ζ : ℂ)) η *
      cauchySquare ζ (conj ξ)

/-- The third literal six-factor term, with the original conjugate-side anchors. -/
def sameHalfSixThird (ζ z : ℍ) (η ξ ρ σ : ℂ) : ℂ :=
  cauchySquare ρ η * cauchySquare (conj (z : ℂ)) ρ * cauchySquare z (conj ξ) *
    cauchySquare ζ (conj σ) * cauchySquare (conj (ζ : ℂ)) η *
      cauchySquare (conj σ) (conj ξ)

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson.SourceKernel
