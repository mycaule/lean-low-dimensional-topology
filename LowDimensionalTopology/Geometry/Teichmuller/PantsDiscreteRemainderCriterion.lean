/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsSimultaneousPeriod
public import LowDimensionalTopology.Geometry.Surfaces.DiscretelyValuedPantsLimits
public import LowDimensionalTopology.Geometry.Teichmuller.PantsIntegralCodeSlope
public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsBoundaryCoverProof
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedClosurePositivePants

/-! The discrete part controls the entire identification of the projective remainder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
local notation "K₀" => (fun a₀ => C₀ a₀ \ range (I₀ a₀))


local notation "N₀" => NonnegativeSpectrum X
local notation "D₀" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "Y₀" => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


/-- Integral lengths and twists give a single common lattice for *every*
coordinate, regardless of the number of gaps in the realizing code. -/
theorem original_pants_integer_quarter_valued
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (L : L₁)
    (htrace : ∀ j, range (D.cuff j).curve = range (L j).val)
    (Θ : C(nativeFrickeImage hA, J₀ → ℝ)) (H : D₀ ≃ₜ P₁)
    (hlen : ∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ))
    (htw : ∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) * Θ ((Y₀).symm x) j)
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D' : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D m D') (j : J₀),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D'.phase j)
    (Q : PantsSublinearEstimate D₀ (fun j => (L j).freeClass) H) :
    Q.integer_quarter_valued := by
  intro x hl hv b
  by_cases hb : b ∈ range (fun j => (L j).freeClass)
  · obtain ⟨j,rfl⟩ := hb
    obtain ⟨n,hn⟩ := hl j
    refine ⟨4*n,?_⟩
    rw [Q.spectrum_cuff x,hn]
    push_cast
    ring
  choose l hl' using hl
  choose v hv' using hv
  obtain ⟨p,hp⟩ := (original_pants_period_model R hg hgenus hA hAlt
    D L htrace Θ H hlen htw hphase b hb).2
  obtain ⟨m,hm⟩ := pantsCode_tendsto_quarter_integer_of_cosh p x l v hl' hv'
    (fun y => ((H.symm y).val b : ℝ)) (fun y => ((H.symm y).val b).property) hp
  exact ⟨m,tendsto_nhds_unique (Q.tendsto_scaled_length x b) hm⟩

set_option quotPrecheck false in
local notation "W₁" => closure (range (fun p : Ioi (0 : ℝ) × A₀ =>
  Subtype.val (weightedIntersectionSpectrum R hg hgenus hGeom p)))
local notation "Chart" => Unproved.Teichmuller.NativePantsIntersectionChart R hg hgenus hA hAlt hGeom

/-- The only remaining input here concerns actual nonzero rays on a
single discrete lattice. No comparison with measured foliations is assumed. -/
theorem fricke_remainder_eq_of_discrete_spectra (a₀ : A₀)
    (h : ∀ f : V₀, π₀ f ∈ K₀ a₀ → WDiscretelyValued f.val → f.val ∈ W₁) :
    K₀ a₀ = B₀ := by
  let _ : Nonempty J₀ := ⟨⟨0, by omega⟩⟩
  have hB : j₀ a₀ ∈ B₀ := subset_closure (mem_range_self _)
  obtain ⟨S,hS,hc⟩ := frickeClosure_finite_pants_cover R hg hgenus hA hAlt hGeom a₀
  obtain ⟨L,hL,_⟩ := hc _ (originalThurstonBoundary_subset_fricke_remainder R hg hgenus
    hA hAlt hGeom a₀ hB).1
  obtain ⟨hi,hs⟩ := hS L hL
  obtain ⟨inc,D,Θ,H,ht,hlen,htw,hφ⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hgenus hA hAlt M₁ L hi hs
  obtain ⟨Q⟩ := original_pants_sublinear_estimate R hg hgenus hA hAlt D L ht Θ H hlen htw hφ
  exact Q.remainder_eq_of_quarter_valued_limits R hg hgenus hA hAlt hGeom a₀
    (original_pants_integer_quarter_valued R hg hgenus hA hAlt D L ht Θ H hlen htw hφ Q) h

/-- Equivalence of the original chart requirement with the reverse inclusion. -/
theorem nativePantsIntersectionChart_iff_remainder_eq (a₀ : A₀) :
    Chart ↔ K₀ a₀ = B₀ :=
  ⟨fricke_remainder_eq_of_pants_chart R hg hgenus hGeom hA hAlt a₀,
    nativePantsIntersectionChart_of_remainder_eq R hg hgenus hA hAlt hGeom a₀⟩

end LowDimensionalTopology.Geometry.Teichmuller
