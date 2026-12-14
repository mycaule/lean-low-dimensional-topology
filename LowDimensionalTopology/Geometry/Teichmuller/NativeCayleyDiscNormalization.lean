module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeNormalizedCoefficientMap
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S23_QCOnSurfaces
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCayleyPairing

/-! # The actual normalized half-plane map and the source disc normalization -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami LiZhongQC

variable {Γ : Subgroup Deck}

/-- The Cayley conjugate of the original normalized symmetric solution. -/
def nativeCayleyMap (ν : Ball Γ) (w : ℂ) : ℂ :=
  cayley (normalizedMap ν (cayleyInv w))

/-- The unchanged coefficient transported by the actual inverse Cayley derivative. -/
def nativeCayleyCoefficient (ν : Ball Γ) (w : ℂ) : ℂ :=
  planeRepresentative ν.val.val (cayleyInv w) *
    (conj (deriv cayleyInv w) / deriv cayleyInv w)

/-- The coefficient is the same Cayley transport used for the original WP integrals. -/
theorem nativeCayleyCoefficient_eq_cayleyBeltrami (ν : Ball Γ) {w : ℂ}
    (hw : w ∈ unitDisc) :
    nativeCayleyCoefficient ν w = WeilPetersson.cayleyBeltrami ν.val.val w := by
  have hi : cayleyInv = Hyperbolic.inverseCayleyFormula := by
    funext z
    simp only [cayleyInv, Hyperbolic.inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
  have hd : deriv cayleyInv w = WeightedQuadraticBergman.inverseCayleyDerivative w := by
    rw [hi]
    simpa only [Complex.UnitDisc.coe_mk, WeightedQuadraticBergman.inverseCayleyDerivative] using
      (Hyperbolic.hasDerivAt_inverseCayleyFormula
        (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))).deriv
  rw [nativeCayleyCoefficient, WeilPetersson.cayleyBeltrami, hd, hi]
  congr 1

/-- The actual half-plane solution gives a quasiconformal self-map of the disc. -/
theorem nativeCayleyMap_quasiconformal (ν : Ball Γ) :
    IsQuasiconformal (nativeCayleyMap ν) unitDisc := by
  obtain ⟨K, hK, _, _, _, _, hU, _⟩ := normalizedMap_spec ν
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  have hF : IsKQC (normalizedMap ν) upperHalf K :=
    nx_isKQC_restrict hK isOpen_upperHalf (subset_univ _)
  have hC : IsKQC cayley upperHalf 1 :=
    isKQC_one_of_conformal isOpen_upperHalf isConformalOnto_cayley
  have hsub : (normalizedMap ν ∘ cayleyInv) '' unitDisc ⊆ upperHalf := by
    rw [image_comp, s35a_x_isConformalOnto_cayleyInv.2.2, hU]
  have h := thm7_1_comp
    (thm7_1_comp hI hF s35a_x_isConformalOnto_cayleyInv.2.2.subset) hC hsub
  refine ⟨K, ?_⟩
  change IsKQC (fun w => cayley (normalizedMap ν (cayleyInv w))) unitDisc K
  simpa only [one_mul, mul_one, Function.comp_def] using h

theorem nativeCayleyMap_image (ν : Ball Γ) :
    nativeCayleyMap ν '' unitDisc = unitDisc := by
  obtain ⟨_, _, _, _, _, _, hU, _⟩ := normalizedMap_spec ν
  change (cayley ∘ (normalizedMap ν ∘ cayleyInv)) '' unitDisc = unitDisc
  rw [image_comp, image_comp, s35a_x_isConformalOnto_cayleyInv.2.2,
    hU, isConformalOnto_cayley.2.2]

/-- Its dilatation is precisely the original coefficient with the true Cayley phase. -/
theorem nativeCayleyMap_dilatation_ae (ν : Ball Γ) :
    ∀ᵐ w ∂(volume.restrict unitDisc),
      complexDilatation (nativeCayleyMap ν) w = nativeCayleyCoefficient ν w := by
  obtain ⟨_, hK, _, _, _, _, hU, hd⟩ := normalizedMap_spec ν
  have hI := s35a_x_isConformalOnto_cayleyInv
  have hC := isConformalOnto_cayley
  have hIK : IsKQC cayleyInv unitDisc 1 := isKQC_one_of_conformal isOpen_ball hI
  have hFc : Continuous (normalizedMap ν) := continuousOn_univ.mp hK.2.2.1.1
  filter_upwards [s23_c2_ae_pullback hIK hI.2.2.subset hd,
    ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
  have hz : cayleyInv w ∈ upperHalf := hI.mapsTo hwD
  have hFz : normalizedMap ν (cayleyInv w) ∈ upperHalf :=
    normalizedMap_mapsTo_upper ν hz
  have hId : DifferentiableAt ℂ cayleyInv w :=
    hI.1.differentiableAt (isOpen_ball.mem_nhds hwD)
  have hCd : DifferentiableAt ℂ cayley (cayleyInv w) :=
    hC.1.differentiableAt (isOpen_upperHalf.mem_nhds hz)
  have hST : ∀ᶠ v in 𝓝 w, cayley (cayleyInv v) = v :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hwD)
      (fun v hv => cayley_cayleyInv (mem_ball_zero_iff.mp hv))
  have hTS : ∀ᶠ u in 𝓝 (cayleyInv w), cayleyInv (cayley u) = u :=
    Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hz)
      (fun u hu => cayleyInv_cayley hu)
  have hTS' : ∀ᶠ u in 𝓝 (normalizedMap ν (cayleyInv w)), cayleyInv (cayley u) = u :=
    Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hFz)
      (fun u hu => cayleyInv_cayley hu)
  have hR := s23_dilatation_comp_right (g := cayley ∘ normalizedMap ν) hId hCd hST hTS
  have hL := s23_dilatation_comp_left hFc.continuousAt
    (hC.1.differentiableAt (isOpen_upperHalf.mem_nhds hFz))
    (hI.1.differentiableAt (isOpen_ball.mem_nhds (hC.mapsTo hFz))) hTS'
  change complexDilatation ((cayley ∘ normalizedMap ν) ∘ cayleyInv) w = _
  rw [hR, hL, hw]
  rfl

/-- A genuine measurable subunit disc coefficient is produced for the source map. -/
theorem nativeCayleyCoefficient_isBeltrami (ν : Ball Γ) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ IsBeltramiCoeff (nativeCayleyCoefficient ν) unitDisc k := by
  obtain ⟨K, hK⟩ := nativeCayleyMap_quasiconformal ν
  obtain ⟨hβ, _⟩ := thm10_2_genHomeoSolution_of_isKQC hK
  have hK1 : 1 ≤ K := hK.2.1
  have hp : 0 < K + 1 := by linarith
  refine ⟨(K - 1) / (K + 1), div_nonneg (by linarith) hp.le, ?_, ?_⟩
  · rw [div_lt_one hp]
    linarith
  · refine ⟨hβ.1.congr (nativeCayleyMap_dilatation_ae ν), ?_⟩
    filter_upwards [hβ.2, nativeCayleyMap_dilatation_ae ν] with w hw he
    simpa only [he] using hw

/-- A pointwise representative of the same original transported coefficient
gives the same normalization bridge, including harmonic representatives. -/
theorem nativeCayleyMap_source_normalization_of_ae (ν : Ball Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ) :
    ∃ A : ℂ → ℂ, IsConformalOnto A unitDisc unitDisc ∧
      ∀ w ∈ unitDisc,
        TakhtajanTeo.wD κ w = A (nativeCayleyMap ν w) := by
  obtain ⟨k, hk0, hk1, hnative⟩ := nativeCayleyCoefficient_isBeltrami ν
  have hκ : IsBeltramiCoeff κ unitDisc k := by
    refine ⟨hnative.1.congr hκae, ?_⟩
    filter_upwards [hnative.2, hκae] with w hw he
    simpa only [he] using hw
  have hW := TakhtajanTeo.wD_spec hk0 hk1 hκ
  have hWD := TakhtajanTeo.wD_image_disc hk0 hk1 hκ
  have hWQ : IsQuasiconformal (TakhtajanTeo.wD κ) unitDisc := by
    obtain ⟨K, hK⟩ := hW.1
    exact ⟨K, nx_isKQC_restrict hK isOpen_ball (subset_univ _)⟩
  have hWd : ∀ᵐ w ∂(volume.restrict unitDisc),
      complexDilatation (TakhtajanTeo.wD κ) w = κ w := by
    filter_upwards [ae_restrict_of_ae hW.2.2.2.2,
      ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
    simpa only [TakhtajanTeo.extD, ite_eq_left (mem_ball_zero_iff.mp hwD)] using hw
  have hsame : ∀ᵐ w ∂(volume.restrict unitDisc),
      complexDilatation (nativeCayleyMap ν) w = complexDilatation (TakhtajanTeo.wD κ) w := by
    filter_upwards [nativeCayleyMap_dilatation_ae ν, hκae, hWd] with w hC hκw hWw
    exact hC.trans (hκw.trans hWw.symm)
  exact uq_conformal_auto isOpen_ball (nativeCayleyMap_quasiconformal ν) hWQ
    (nativeCayleyMap_image ν) hWD hsame

/-- The two actual normalizations differ by a disc automorphism depending on ν.
The source fixes zero, one and infinity in the plane; the conjugated half-plane
solution keeps its original boundary normalization. -/
theorem nativeCayleyMap_source_normalization (ν : Ball Γ) :
    ∃ A : ℂ → ℂ, IsConformalOnto A unitDisc unitDisc ∧
      ∀ w ∈ unitDisc,
        TakhtajanTeo.wD (nativeCayleyCoefficient ν) w = A (nativeCayleyMap ν w) :=
  nativeCayleyMap_source_normalization_of_ae ν (nativeCayleyCoefficient ν) Filter.EventuallyEq.rfl

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
