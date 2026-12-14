/-
Selected full integral comparison proofs from
xiaodaonaoyangyang-prog/takhtajan_teo_wp,
TakhtajanTeo/Ch1/S1_3_Fuchsian.lean and
TakhtajanTeo/Ch1/FundDomainDisc.lean, and pairing definitions from
TakhtajanTeo/Ch1/S8_FiniteDimensional.lean, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
The source chosen disc domain and first-linear pairing are retained.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFundamentalReflection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

def IsGammaInvD (Γ : Subgroup SL2C) (μ : ℂ → ℂ) : Prop :=
  ∀ g ∈ Γ, ∀ z ∈ unitDisc, μ (mob g z) * (conj (deriv (mob g) z) / deriv (mob g) z) = μ z

def quotIntD (Γ : Subgroup SL2C) (f : ℂ → ℂ) : ℂ := ∫ z in fundDomainOn Γ unitDisc, f z

def innerGamma (Γ : Subgroup SL2C) (f g : ℂ → ℂ) : ℂ := quotIntD Γ fun z => f z * conj (g z) * rho z

private theorem fdq_integrable_sum_transfer {ι : Type*} [Countable ι]
    (μ ν : ι → Measure ℂ) (f : ℂ → ℂ)
    (hi : ∀ i, Integrable f (μ i) → Integrable f (ν i))
    (hn : ∀ i, (∫ x, ‖f x‖ ∂μ i) = ∫ x, ‖f x‖ ∂ν i)
    (h : Integrable f (Measure.sum μ)) : Integrable f (Measure.sum ν) := by
  obtain ⟨hparts, hsum⟩ := integrable_sum_measure_iff.mp h
  exact integrable_sum_measure (fun i => hi i (hparts i)) (hsum.congr hn)

theorem fdq_integral_sum_compare {ι : Type*} [Countable ι]
    (μ ν : ι → Measure ℂ) (f : ℂ → ℂ)
    (hi : ∀ i, Integrable f (μ i) ↔ Integrable f (ν i))
    (hn : ∀ i, (∫ x, ‖f x‖ ∂μ i) = ∫ x, ‖f x‖ ∂ν i)
    (hv : ∀ i, (∫ x, f x ∂μ i) = ∫ x, f x ∂ν i) :
    (∫ x, f x ∂Measure.sum μ) = ∫ x, f x ∂Measure.sum ν := by
  have hiff : Integrable f (Measure.sum μ) ↔ Integrable f (Measure.sum ν) :=
    ⟨fdq_integrable_sum_transfer μ ν f (fun i => (hi i).mp) hn,
      fdq_integrable_sum_transfer ν μ f (fun i => (hi i).mpr) (fun i => (hn i).symm)⟩
  by_cases h : Integrable f (Measure.sum μ)
  · rw [integral_sum_measure h, integral_sum_measure (hiff.mp h)]
    exact tsum_congr hv
  · rw [integral_undef h, integral_undef (mt hiff.mpr h)]

theorem fdq_mob_integral_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SL2C) {s : Set ℂ} (hs : MeasurableSet s)
    (hD : ∀ w ∈ s, g 1 0 * w + g 1 1 ≠ 0) (f : ℂ → E) :
    (∫ u in mob g '' s, f u) = ∫ w in s, (‖deriv (mob g) w‖ ^ 2) • f (mob g w) := by
  have hinj : InjOn (mob g) s := by
    intro x hx y hy heq
    rw [← (fd_inv_step g (hD x hx)).2, ← (fd_inv_step g (hD y hy)).2, heq]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun w => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (mob g) w)).restrictScalars ℝ)
    (fun w hw => ((fd_mob_differentiableAt g (hD w hw)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) hinj f]
  apply setIntegral_congr_fun hs
  intro w hw
  simp only [det_restrictScalars_toSpanSingleton]
  rw [abs_of_nonneg (sq_nonneg ‖deriv (mob g) w‖)]

theorem fdq_mob_integrable_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SL2C) {s : Set ℂ} (hs : MeasurableSet s)
    (hD : ∀ w ∈ s, g 1 0 * w + g 1 1 ≠ 0) (f : ℂ → E) :
    IntegrableOn f (mob g '' s) ↔
      IntegrableOn (fun w => (‖deriv (mob g) w‖ ^ 2) • f (mob g w)) s := by
  have hinj : InjOn (mob g) s := by
    intro x hx y hy heq
    rw [← (fd_inv_step g (hD x hx)).2, ← (fd_inv_step g (hD y hy)).2, heq]
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (f' := fun w => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (mob g) w)).restrictScalars ℝ)
    (fun w hw => ((fd_mob_differentiableAt g (hD w hw)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) hinj f]
  apply integrableOn_congr_fun _ hs
  intro w hw
  simp only [det_restrictScalars_toSpanSingleton]
  rw [abs_of_nonneg (sq_nonneg ‖deriv (mob g) w‖)]

theorem fdq_inv_action_congr {g h : SL2C} (heq : mob g = mob h) : mob g⁻¹ = mob h⁻¹ := by
  rcases fd_mob_eq heq with rfl | rfl
  · rfl
  · rw [fd_inv_neg, fd_mob_neg]

theorem fdqD_tile_image (g : SL2C) (hg : IsSU11 g) {F G : Set ℂ}
    (hF : F ⊆ unitDisc) (hG : G ⊆ unitDisc) :
    mob g '' (F ∩ mob g ⁻¹' G) = G ∩ mob g⁻¹ ⁻¹' F := by
  ext y
  constructor
  · rintro ⟨w, ⟨hwF, hwG⟩, rfl⟩
    have hback := (fd_inv_step g (fdD_denom_ne hg (mem_ball_zero_iff.mp (hF hwF)))).2
    exact ⟨hwG, by simpa only [mem_preimage, hback] using hwF⟩
  · rintro ⟨hyG, hyF⟩
    have hback := (fd_inv_step g⁻¹ (fdD_denom_ne (isSU11_inv hg) (mem_ball_zero_iff.mp (hG hyG)))).2
    rw [inv_inv] at hback
    exact ⟨mob g⁻¹ y, ⟨hyF, by simpa only [mem_preimage, hback] using hyG⟩, hback⟩

theorem fdqD_tile_compare {F G : Set ℂ}
    (hFm : MeasurableSet F) (hGm : MeasurableSet G)
    (hFe : F ⊆ unitDisc) (hGe : G ⊆ unitDisc)
    {g : SL2C} (hg : IsSU11 g) (f : ℂ → ℂ)
    (hinv : ∀ᵐ w ∂(volume.restrict unitDisc),
      (‖deriv (mob g) w‖ ^ 2) • f (mob g w) = f w) :
    (IntegrableOn f (G ∩ mob g⁻¹ ⁻¹' F) ↔ IntegrableOn f (F ∩ mob g ⁻¹' G)) ∧
    (∫ w in G ∩ mob g⁻¹ ⁻¹' F, f w) = (∫ w in F ∩ mob g ⁻¹' G, f w) ∧
    (∫ w in G ∩ mob g⁻¹ ⁻¹' F, ‖f w‖) = (∫ w in F ∩ mob g ⁻¹' G, ‖f w‖) := by
  have hs : MeasurableSet (F ∩ mob g ⁻¹' G) := hFm.inter ((fd_measurable_mob g) hGm)
  have hD : ∀ w ∈ F ∩ mob g ⁻¹' G, g 1 0 * w + g 1 1 ≠ 0 :=
    fun w hw => fdD_denom_ne hg (mem_ball_zero_iff.mp (hFe hw.1))
  have heq : (fun w => (‖deriv (mob g) w‖ ^ 2) • f (mob g w)) =ᵐ[
      volume.restrict (F ∩ mob g ⁻¹' G)] f :=
    ae_restrict_of_ae_restrict_of_subset (fun w hw => hFe hw.1) hinv
  have hnorm : (fun w => (‖deriv (mob g) w‖ ^ 2) • ‖f (mob g w)‖) =ᵐ[
      volume.restrict (F ∩ mob g ⁻¹' G)] (fun w => ‖f w‖) := by
    filter_upwards [heq] with w hw
    have hn := congrArg norm hw
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖deriv (mob g) w‖),
      smul_eq_mul] using hn
  rw [← fdqD_tile_image g hg hFe hGe]
  exact ⟨(fdq_mob_integrable_image g hs hD f).trans (integrableOn_congr_fun_ae heq),
    (fdq_mob_integral_image g hs hD f).trans (integral_congr_ae heq),
    (fdq_mob_integral_image g hs hD (fun w => ‖f w‖)).trans (integral_congr_ae hnorm)⟩

theorem fdqD_integral_independent {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ)
    {F G : Set ℂ} (hF : IsFundDomainD Γ F) (hG : IsFundDomainD Γ G)
    (f : ℂ → ℂ)
    (hinv : ∀ g ∈ Γ, ∀ᵐ w ∂(volume.restrict unitDisc),
      (‖deriv (mob g) w‖ ^ 2) • f (mob g w) = f w) :
    (∫ w in F, f w) = ∫ w in G, f w := by
  classical
  let : DiscreteTopology Γ := hΓ.2
  let A := (fun g : SL2C => mob g) '' (Γ : Set SL2C)
  let : Countable A := (fd_countable (Γ := Γ)).image _ |>.to_subtype
  let r : A → SL2C := fun a => Classical.choose a.property
  have hr : ∀ a : A, r a ∈ Γ ∧ mob (r a) = a.val :=
    fun a => Classical.choose_spec a.property
  have hi : Function.Injective (fun a : A => mob (r a)) := by
    intro a b hab
    apply Subtype.ext
    exact (hr a).2.symm.trans (hab.trans (hr b).2)
  have ho : ∀ g ∈ Γ, ∃ a : A, mob (r a) = mob g := by
    intro g hg
    exact ⟨⟨mob g, g, hg, rfl⟩, (hr ⟨mob g, g, hg, rfl⟩).2⟩
  have hii : Function.Injective (fun a : A => mob (r a)⁻¹) := by
    intro a b hab
    apply hi
    simpa only [inv_inv] using fdq_inv_action_congr hab
  have hoi : ∀ g ∈ Γ, ∃ a : A, mob (r a)⁻¹ = mob g := by
    intro g hg
    obtain ⟨a, ha⟩ := ho g⁻¹ (Γ.inv_mem hg)
    exact ⟨a, by simpa only [inv_inv] using fdq_inv_action_congr ha⟩
  have hμ := fdqD_partition_measure hF.1 hF.2.1 hG r (fun a => (hr a).1) ho hi
  have hν := fdqD_partition_measure hG.1 hG.2.1 hF
    (fun a : A => (r a)⁻¹) (fun a => Γ.inv_mem (hr a).1) hoi hii
  change (∫ w, f w ∂volume.restrict F) = ∫ w, f w ∂volume.restrict G
  rw [hμ, hν]
  apply fdq_integral_sum_compare _ _ f
  · intro a
    exact (fdqD_tile_compare hF.1 hG.1 hF.2.1 hG.2.1 (hΓ.1 _ (hr a).1) f (hinv (r a) (hr a).1)).1.symm
  · intro a
    exact (fdqD_tile_compare hF.1 hG.1 hF.2.1 hG.2.1 (hΓ.1 _ (hr a).1) f (hinv (r a) (hr a).1)).2.2.symm
  · intro a
    exact (fdqD_tile_compare hF.1 hG.1 hF.2.1 hG.2.1 (hΓ.1 _ (hr a).1) f (hinv (r a) (hr a).1)).2.1.symm

/-- The source's literal first-linear pairing can be evaluated on any
genuine disc fundamental domain of the same matrix group. -/
theorem innerGamma_eq_integral {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ)
    {F : Set ℂ} (hF : IsFundDomainD Γ F) {μ ν : ℂ → ℂ}
    (hμ : IsGammaInvD Γ μ) (hν : IsGammaInvD Γ ν) :
    innerGamma Γ μ ν = ∫ z in F, μ z * conj (ν z) * rho z := by
  have hchosen := isFundDomainOn_fundDomainOn_of_exists ⟨F, hF⟩
  unfold innerGamma quotIntD
  apply fdqD_integral_independent hΓ hchosen hF
  intro g hg
  filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet unitDisc)] with z hz
  have hden := fdD_denom_ne (hΓ.1 g hg) (mem_ball_zero_iff.mp hz)
  have hd : deriv (mob g) z ≠ 0 := by
    rw [gam_mob_deriv hden]
    exact one_div_ne_zero (pow_ne_zero 2 hden)
  have hcd : conj (deriv (mob g) z) ≠ 0 := (map_ne_zero conj).mpr hd
  have hpair : μ (mob g z) * conj (ν (mob g z)) = μ z * conj (ν z) := by
    rw [← hμ g hg z hz, ← hν g hg z hz]
    simp only [map_mul, map_div₀, Complex.conj_conj]
    field_simp [hd, hcd]
  have hρ := gam_rho_mob_jacobian (hΓ.1 g hg) hden
  rw [Complex.real_smul]
  calc
    _ = (μ (mob g z) * conj (ν (mob g z))) *
        ((rho (mob g z) * ‖deriv (mob g) z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    _ = _ := by rw [hρ, hpair]

end TakhtajanTeo
