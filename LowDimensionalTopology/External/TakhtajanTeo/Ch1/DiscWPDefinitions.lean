/-
Selected definitions from xiaodaonaoyangyang-prog/takhtajan_teo_wp,
TakhtajanTeo/Ch1/S8_FiniteDimensional.lean, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
The actual normalized solution, harmonic projector and moving integration
domain are unchanged; no finite-variation theorem is assumed here.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscPeterssonPairing

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped ComplexConjugate

namespace TakhtajanTeo
open LiZhongQC

/-- The source harmonic projector on the disc. -/
def harmonicProjD (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  3 * (1 - ‖z‖ ^ 2) ^ 2 / Real.pi * ∫ ζ in unitDisc, μ ζ / (1 - ζ * conj z) ^ 4

/-- The source normalized right-translation derivative in the disc model. -/
def RnmD (ν κ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fun u => ν u / (1 - ‖κ u‖ ^ 2) * (dz (wD κ) u / conj (dz (wD κ) u)))
    (Function.invFun (wD κ) z)

/-- The source WP family integrates over the image of its same chosen
domain under its actual normalized solution. -/
def gGamma (Γ : Subgroup SL2C) (μ ν κ : ℂ → ℂ) : ℂ :=
  ∫ z in wD κ '' fundDomainOn Γ unitDisc,
    harmonicProjD (RnmD μ κ) z * conj (harmonicProjD (RnmD ν κ) z) * rho z

/-- The actual source normalization selects the identity at zero coefficient. -/
theorem wD_zero : wD (0 : ℂ → ℂ) = id := by
  have hzero : IsBeltramiCoeff (0 : ℂ → ℂ) unitDisc 0 :=
    ⟨aestronglyMeasurable_zero, Eventually.of_forall (by simp)⟩
  have hW := wD_spec (le_refl 0) zero_lt_one hzero
  have hid : IsQuasiconformal (id : ℂ → ℂ) univ :=
    ⟨1, isKQC_one_of_conformal isOpen_univ (isConformalOnto_id univ)⟩
  apply thm13_5_uniqueness_plane hW.1 hid hW.2.1 (image_id _) ?_
    hW.2.2.1 hW.2.2.2.1 rfl rfl
  filter_upwards [hW.2.2.2.2] with z hz
  rw [hz, nxT_complexDilatation_id]
  simp [extD]

theorem RnmD_zero (μ : ℂ → ℂ) : RnmD μ 0 = μ := by
  have hi : Function.invFun (id : ℂ → ℂ) = id :=
    Function.invFun_eq_of_injective_of_rightInverse Function.injective_id (fun _ => rfl)
  funext z
  simp [RnmD, wD_zero, hi, dz, fderiv_id, Complex.I_mul_I]

theorem fundDomainOn_measurable (Γ : Subgroup SL2C) (D : Set ℂ) :
    MeasurableSet (fundDomainOn Γ D) := by
  unfold fundDomainOn
  split_ifs with h
  · exact h.choose_spec.1
  · exact MeasurableSet.empty

theorem fundDomainOn_subset (Γ : Subgroup SL2C) (D : Set ℂ) : fundDomainOn Γ D ⊆ D := by
  unfold fundDomainOn
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact empty_subset _

/-- At the actual zero solution, fixed vectors of the unchanged source
projector give precisely its chosen-domain Petersson pairing. -/
theorem gGamma_zero_eq_innerGamma (Γ : Subgroup SL2C) {μ ν : ℂ → ℂ}
    (hμ : EqOn (harmonicProjD μ) μ unitDisc) (hν : EqOn (harmonicProjD ν) ν unitDisc) :
    gGamma Γ μ ν 0 = innerGamma Γ μ ν := by
  simp only [gGamma, RnmD_zero, wD_zero, image_id, innerGamma, quotIntD]
  apply setIntegral_congr_fun (fundDomainOn_measurable Γ unitDisc)
  intro z hz
  change harmonicProjD μ z * conj (harmonicProjD ν z) * rho z =
    μ z * conj (ν z) * rho z
  rw [hμ (fundDomainOn_subset Γ unitDisc hz), hν (fundDomainOn_subset Γ unitDisc hz)]

end TakhtajanTeo
