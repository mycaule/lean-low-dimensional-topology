/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaCoefficientHolomorphicDisk
public import LowDimensionalTopology.Geometry.Teichmuller.PositiveMarkedTeichmullerMaps
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaSourceRealization

/-! The actual extremal Teichmuller map supplies its literal coefficient
disk and the sharp Kobayashi upper bound from the identity marking. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Metric Topology
open scoped UpperHalfPlane Manifold ContDiff Complex.UnitDisc ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC Hyperbolic GammaMeasurableBeltrami KobayashiCore

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "hfree" => s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "E" => sourceGammaEquiv R hg hR hP hΓ hfree hp
local notation "Δ" => extendedUnitDisc
local notation "o" => TeichGamma.origin Γ

/-- The full-log Poincare cost of the actual extremal coefficient disk is
the original full-log Teichmuller distance from the group origin. -/
theorem gamma_kobayashiEDist_origin_le_teichDistance :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    ∀ b : TeichGamma Γ,
      kobayashiEDist (d := 3 * g - 3) o b ≤ ENNReal.ofReal (2 * teichDistanceGamma o b) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  dsimp only
  intro b
  by_cases hob : o = b
  · subst b
    rw [kobayashiEDist_self]
    exact bot_le
  let m₀ := (MarkedRiemannSurface.refl R).toSource
  obtain ⟨n, hn⟩ := Quot.exists_rep (E b)
  have hm₀ : E o = (Quot.mk _ m₀ : TeichSpace X) := sourceGammaEquiv_origin R hg hR hP hΓ hfree hp
  have hne : (Quot.mk _ m₀ : TeichSpace X) ≠ Quot.mk _ n := by
    intro he
    apply hob
    apply (E).injective
    exact hm₀.trans (he.trans hn)
  obtain ⟨F⟩ := PositiveMarkedTeichmullerMap.exists_of_ne hg (R.hasSourceGenus hR) m₀ n hne
  let f : X ≃ₜ n.X.carrier := F.map
  have hF : IsTeichmullerMap f F.initial F.terminal F.parameter := F.isTeich
  have hμ : IsBeltramiCoeff (s27u_liftCoeff p f) upperHalf F.parameter := by
    obtain ⟨K, hK⟩ := hF.qc
    refine ⟨(s27u_liftCoeff_isBeltramiCoeff hp hK).1, ?_⟩
    filter_upwards [s27v_liftCoeff_teichmullerMap hp hF] with z hz
    rw [hz.2, norm_div, norm_mul, Complex.norm_of_nonneg F.isTeich.k_nonneg,
      Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
      mul_div_assoc, div_self (norm_ne_zero_iff.mpr hz.1), mul_one]
  let μ : Ball Γ := ofCoefficientBall F.isTeich.k_nonneg F.isTeich.k_lt_one hμ
    (s27u_liftCoeff_isGammaCompatible hp f)
  have hμnorm : ‖μ.val‖ ≤ F.parameter :=
    norm_ofCoefficient_le F.isTeich.k_nonneg hμ (s27u_liftCoeff_isGammaCompatible hp f)
  let η : Space Γ := ((F.parameter⁻¹ : ℝ) : ℂ) • μ.val
  have hη : ‖η‖ ≤ 1 := by
    dsimp only [η]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr F.parameter_pos)]
    exact (inv_mul_le_one₀ F.parameter_pos).mpr hμnorm
  have hkη : (F.parameter : ℂ) • η = μ.val := by
    dsimp only [η]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ F.parameter_pos.ne', Complex.ofReal_one,
      one_smul]
  have hμplane : s27u_liftCoeff p f =ᵐ[volume.restrict upperHalf]
      planeRepresentative μ.val.val := by
    apply ae_plane_iff.mpr
    filter_upwards [ofCoefficient_coe_ae hμ (s27u_liftCoeff_isGammaCompatible hp f)] with z hz
    exact hz.symm.trans (planeRepresentative_coe μ.val.val z).symm
  let mF : MarkedRS X := ⟨n.X, f, hF.qc⟩
  have hμclass : E (Quotient.mk _ (toSourceGamma μ)) = (Quot.mk _ n : TeichSpace X) := by
    have hreal := coefficientProjectionBall_realization R hg hR hP hΓ hfree hp μ mF hμplane
    rw [toSource_coefficientProjectionBall] at hreal
    have hmn : (Quot.mk _ mF : TeichSpace X) = Quot.mk _ n := by
      apply Quot.sound
      exact ⟨Homeomorph.refl n.X.carrier, isBiholomorphic_id, F.compatible⟩
    exact hreal.trans hmn
  have hμb : (Quotient.mk _ (toSourceGamma μ) : TeichGamma Γ) = b :=
    (E).injective (hμclass.trans hn)
  let zeroB : Ball Γ := ⟨0, by simp⟩
  have hzeroB : coefficientProjectionBall R hg hR hP hΓ hfree hp zeroB = basePoint R := by
    have hz := coefficientProjection_zero R hg hR hP hΓ hfree hp
    simpa only [coefficientProjection, norm_zero, zero_lt_one, ↓reduceDIte] using hz
  have hzeroClass : (Quotient.mk _ (toSourceGamma zeroB) : TeichGamma Γ) = o := by
    calc
      _ = (gammaEquiv R hg hR hP hΓ hfree hp)
          (coefficientProjectionBall R hg hR hP hΓ hfree hp zeroB) :=
        ((gammaEquiv R hg hR hP hΓ hfree hp).apply_symm_apply _).symm
      _ = _ := (congrArg (gammaEquiv R hg hR hP hΓ hfree hp) hzeroB).trans
        (gammaEquiv_basePoint R hg hR hP hΓ hfree hp)
  let a₀ : Δ := discFiniteHomeomorph.symm 0
  let kD : 𝔻 := ⟨(F.parameter : ℂ), by
    simpa only [Subsemigroup.mem_unitBall, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos F.parameter_pos] using F.isTeich.k_lt_one⟩
  let b₀ : Δ := discFiniteHomeomorph.symm kD
  have ha₀ : gammaCoefficientDisk η hη a₀ = o := by
    have hz : discFiniteChart a₀ = 0 :=
      congrArg (fun z : 𝔻 => (z : ℂ)) (discFiniteHomeomorph.apply_symm_apply 0)
    have he : (⟨discFiniteChart a₀ • η,
      mem_ball_zero_iff.mpr (norm_disc_smul_lt_one η hη a₀)⟩ : Ball Γ) = zeroB := by
      apply Subtype.ext
      simp only [hz, zero_smul, zeroB]
    exact (congrArg (fun ν : Ball Γ => (Quotient.mk _ (toSourceGamma ν) : TeichGamma Γ)) he).trans
      hzeroClass
  have hb₀ : gammaCoefficientDisk η hη b₀ = b := by
    have hk : discFiniteChart b₀ = (F.parameter : ℂ) :=
      congrArg (fun z : 𝔻 => (z : ℂ)) (discFiniteHomeomorph.apply_symm_apply kD)
    have he : (⟨discFiniteChart b₀ • η,
      mem_ball_zero_iff.mpr (norm_disc_smul_lt_one η hη b₀)⟩ : Ball Γ) = μ :=
      Subtype.ext (by change discFiniteChart b₀ • η = μ.val; rw [hk]; exact hkη)
    exact (congrArg (fun ν : Ball Γ => (Quotient.mk _ (toSourceGamma ν) : TeichGamma Γ)) he).trans hμb
  have hbound := gammaCoefficientDisk_kobayashi_bound R hg hR hΓ hp η hη
    F.isTeich.k_nonneg F.isTeich.k_lt_one
  have hdist : 2 * teichDistanceGamma o b = Real.log ((1 + F.parameter) / (1 - F.parameter)) := by
    calc
      _ = 2 * teichDistance (E o) (E b) := congrArg (fun r : ℝ => 2 * r)
        (sourceGammaEquiv_distance R hg hR hP hΓ hfree hp o b)
      _ = QCBookMetric.bookDistance (E o) (E b) :=
        (QCBookMetric.bookDistance_eq_two_mul (E o) (E b)).symm
      _ = QCBookMetric.bookDistance (Quot.mk _ m₀ : TeichSpace X) (Quot.mk _ n) := by
        rw [hm₀, ← hn]
      _ = _ := F.distance hg (R.hasSourceGenus hR)
  have hbound' : kobayashiEDist (d := 3 * g - 3) (gammaCoefficientDisk η hη a₀)
      (gammaCoefficientDisk η hη b₀) ≤
        ENNReal.ofReal (Real.log ((1 + F.parameter) / (1 - F.parameter))) := hbound
  rw [ha₀, hb₀] at hbound'
  exact hbound'.trans_eq (congrArg ENNReal.ofReal hdist.symm)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
