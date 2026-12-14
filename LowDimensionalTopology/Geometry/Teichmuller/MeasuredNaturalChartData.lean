/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredPlaqueCoordinates

/-! Local measured coordinates before a choice of a common complex orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


variable {G : SingularMeasuredFoliation R}

/-- A genuine product neighborhood whose coordinate increments compute
the masses of the two specified transverse measures. -/
def ReadsPair (F G : SingularMeasuredFoliation R) (p : X)
    (e : OpenPartialHomeomorph X ℂ) : Prop :=
  p ∈ e.source ∧ ∃ U ∈ 𝓝 p, Calibrated F (fun x => (e x).re) U ∧
    Calibrated G (fun x => (e x).im) U

/-- A local singular Euclidean chart, without an orientation convention.
The coefficient is given in the chart itself, including at its center. -/
def RawChart (F G : SingularMeasuredFoliation R) (e : OpenPartialHomeomorph X ℂ)
    (Q : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Q e.target ∧
  (∀ x ∈ e.source, Q (e x) = 0 ↔ x ∈ F.atlas.singular) ∧
  ∀ x ∈ e.source, x ∉ F.atlas.singular →
    ∃ g : OpenPartialHomeomorph ℂ ℂ, ReadsPair F G x (e.trans g) ∧
      AnalyticAt ℂ (g : ℂ → ℂ) (e x) ∧
      ∀ᶠ z in 𝓝 (e x), deriv (g : ℂ → ℂ) z ^ 2 = Q z

def HasRawCharts (F G : SingularMeasuredFoliation R) : Prop :=
  ∀ p : X, ∃ (e : OpenPartialHomeomorph X ℂ) (Q : ℂ → ℂ), p ∈ e.source ∧ RawChart F G e Q

/-- Centered local forms determine the possible pair of signs separately
from topological orientation. -/
def SignedChange (p : X) (e d : OpenPartialHomeomorph X ℂ) (f : X ≃ₜ X)
    (a b : ℝ) : Prop :=
  ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    ∀ᶠ x in 𝓝 p,
      (d (f x) - d (f p)).re = s * a * (e x - e p).re ∧
      (d (f x) - d (f p)).im = t * b * (e x - e p).im

/-- Both change of chart and scaling by a single given homeomorphism. -/
def MeasuredChanges (F G : SingularMeasuredFoliation R) (f : X ≃ₜ X)
    (a b : ℝ) : Prop :=
  (∀ p : X, ∀ e d, ReadsPair F G p e → ReadsPair F G p d →
    SignedChange p e d (Homeomorph.refl X) 1 1) ∧
  ∀ p : X, ∀ e d, ReadsPair F G p e → ReadsPair F G (f p) d → SignedChange p e d f a b


end LowDimensionalTopology.Geometry.Teichmuller.Measured
