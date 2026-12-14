/-
Selected full reflection proofs and chosen-domain definitions from
xiaodaonaoyangyang-prog/takhtajan_teo_wp,
TakhtajanTeo/Ch1/S1_1_TeichmullerTheory.lean,
TakhtajanTeo/Ch1/S1_3_Fuchsian.lean,
TakhtajanTeo/Ch1/FundDomainReflect.lean and
TakhtajanTeo/Ch1/S8_FiniteDimensional.lean, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
The source's chosen exterior domain and IsCofinite are unchanged. The reverse
reflection removes only the zero singleton and uses the same source proof.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFundamentalComparison

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

def IsFundDomain (Γ : Subgroup SL2C) (F : Set ℂ) : Prop :=
  MeasurableSet F ∧ F ⊆ unitDiscExterior ∧
    (∀ᵐ z ∂(volume.restrict unitDiscExterior), ∃ g ∈ Γ, mob g z ∈ F) ∧
    ∀ g ∈ Γ, ∀ h ∈ Γ, mob g ≠ mob h → volume (mob g ⁻¹' F ∩ mob h ⁻¹' F ∩ unitDiscExterior) = 0

def fundDomain (Γ : Subgroup SL2C) : Set ℂ := if h : ∃ F, IsFundDomain Γ F then h.choose else ∅

theorem fundDomain_measurable (Γ : Subgroup SL2C) : MeasurableSet (fundDomain Γ) := by
  unfold fundDomain
  split_ifs with h
  · exact h.choose_spec.1
  · exact MeasurableSet.empty

theorem fundDomain_subset (Γ : Subgroup SL2C) : fundDomain Γ ⊆ unitDiscExterior := by
  unfold fundDomain
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact empty_subset _

def hypArea (Γ : Subgroup SL2C) : ℝ≥0∞ := ∫⁻ z in fundDomain Γ, ENNReal.ofReal (rho z)

def IsCofinite (Γ : Subgroup SL2C) : Prop := IsFuchsian Γ ∧ hypArea Γ < ∞

def fundDomainOn (Γ : Subgroup SL2C) (D : Set ℂ) : Set ℂ :=
  if h : ∃ F, IsFundDomainOn Γ D F then h.choose else ∅

theorem refl_involutive : Function.Involutive refl := by
  intro z
  simp [refl]

theorem norm_refl (z : ℂ) : ‖refl z‖ = ‖z‖⁻¹ := by
  simp [refl]

theorem refl_mem_disc_iff {z : ℂ} (hz : z ≠ 0) :
    refl z ∈ unitDisc ↔ z ∈ unitDiscExterior := by
  simp only [unitDisc, mem_ball_zero_iff, unitDiscExterior, mem_ofPred_eq]
  rw [norm_refl]
  exact inv_lt_one₀ (norm_pos_iff.mpr hz)

theorem refl_mem_exterior_iff {z : ℂ} (hz : z ≠ 0) :
    refl z ∈ unitDiscExterior ↔ z ∈ unitDisc := by
  simp only [unitDisc, mem_ball_zero_iff, unitDiscExterior, mem_ofPred_eq]
  rw [norm_refl]
  exact one_lt_inv₀ (norm_pos_iff.mpr hz)

theorem ae_refl {P : ℂ → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ z, P (refl z) :=
  abT_ae_conj_inv h

theorem fdr_measurable_refl : Measurable refl :=
  measurable_inv.comp Complex.continuous_conj.measurable

theorem fdr_mob_refl {g : SL2C} (hg : IsSU11 g) {z : ℂ} (hz0 : z ≠ 0) :
    mob g (refl z) = refl (mob g z) := by
  obtain ⟨h1, h2⟩ := hg
  have hzc : conj z ≠ 0 := (map_ne_zero _).mpr hz0
  have n1 : conj z * (g 0 0 * (conj z)⁻¹ + g 0 1) = g 0 0 + g 0 1 * conj z := by
    field_simp
  have n2 : conj z * (g 1 0 * (conj z)⁻¹ + g 1 1) = g 1 0 + g 1 1 * conj z := by
    field_simp
  have e1 : mob g (refl z) = (g 0 0 + g 0 1 * conj z) / (g 1 0 + g 1 1 * conj z) := by
    unfold mob refl
    rw [← mul_div_mul_left _ _ hzc, n1, n2]
  have e2 : refl (mob g z) = conj (g 1 0 * z + g 1 1) / conj (g 0 0 * z + g 0 1) := by
    unfold mob refl
    rw [map_div₀, inv_div]
  rw [e1, e2]
  simp only [map_add, map_mul, h1, h2, conj_conj]
  congr 1 <;> ring

theorem fdr_ne_zero_of_exterior {z : ℂ} (hz : z ∈ unitDiscExterior) : z ≠ 0 := by
  rintro rfl
  norm_num [unitDiscExterior] at hz

theorem fdr_ne_zero_of_disc_ne {z : ℂ} (hz : z ≠ 0) : (conj z)⁻¹ ≠ 0 :=
  inv_ne_zero ((map_ne_zero _).mpr hz)

theorem fdr_isFundDomainD_refl {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ) {F : Set ℂ}
    (hF : IsFundDomain Γ F) : IsFundDomainD Γ (refl '' F) := by
  have himg : refl '' F = refl ⁻¹' F :=
    congrFun (Set.image_eq_preimage_of_inverse refl_involutive refl_involutive) F
  have hext : MeasurableSet unitDiscExterior :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : ℂ) : volume ({0} : Set ℂ) = 0)
    filter_upwards [this] with z hz
    simpa using hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [himg]; exact fdr_measurable_refl hF.1
  · rintro _ ⟨w, hw, rfl⟩
    exact (refl_mem_disc_iff (fdr_ne_zero_of_exterior (hF.2.1 hw))).mpr (hF.2.1 hw)
  · have hcov := (ae_restrict_iff' hext).mp hF.2.2.1
    have hDm : MeasurableSet unitDisc := measurableSet_ball
    rw [ae_restrict_iff' hDm]
    filter_upwards [ae_refl hcov, h0] with z hz hz0 hzD
    have hzE : refl z ∈ unitDiscExterior := (refl_mem_exterior_iff hz0).mpr hzD
    obtain ⟨g, hg, hgF⟩ := hz hzE
    refine ⟨g, hg, ?_⟩
    have hrz : refl z ≠ 0 := fdr_ne_zero_of_disc_ne hz0
    have := fdr_mob_refl (hΓ.1 g hg) hrz
    rw [refl_involutive z] at this
    rw [himg, mem_preimage, this, refl_involutive]
    exact hgF
  · intro g hg h hh hne
    have hN := hF.2.2.2 g hg h hh hne
    have hae : ∀ᵐ w : ℂ, w ∉ mob g ⁻¹' F ∩ mob h ⁻¹' F ∩ unitDiscExterior :=
      measure_eq_zero_iff_ae_notMem.mp hN
    have hae' := ae_refl hae
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae', h0] with z hz hz0 hzS
    apply hz
    obtain ⟨⟨hg1, hh1⟩, hzD⟩ := hzS
    rw [himg] at hg1 hh1
    refine ⟨⟨?_, ?_⟩, (refl_mem_exterior_iff hz0).mpr hzD⟩
    · have := fdr_mob_refl (hΓ.1 g hg) hz0
      rw [mem_preimage, this]; exact hg1
    · have := fdr_mob_refl (hΓ.1 h hh) hz0
      rw [mem_preimage, this]; exact hh1

theorem fdr_exists_inv : ∃ g : SL2C, (∀ z, mob g z = z⁻¹) ∧ ∀ w : ℂ, w ≠ 0 → g 1 0 * w + g 1 1 ≠ 0 := by
  refine ⟨⟨!![0, I; I, 0], by simp [Matrix.det_fin_two]⟩, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · simp [mob, hz]
    · simp [mob]
      field_simp
  · intro w hw
    simp [hw]

theorem fdr_lintegral_inv {S : Set ℂ} (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, z ≠ 0) (φ : ℂ → ℝ≥0∞) :
    ∫⁻ w in (fun z : ℂ => z⁻¹) '' S, φ w =
      ∫⁻ z in S, ENNReal.ofReal (‖deriv (fun z : ℂ => z⁻¹) z‖ ^ 2) * φ z⁻¹ := by
  obtain ⟨g, hg, hgd⟩ := fdr_exists_inv
  have hfun : mob g = fun z : ℂ => z⁻¹ := funext hg
  have hinj : InjOn (mob g) S := by
    intro x _ y _ h
    simpa [hfun] using h
  have h := fd_lintegral_image g hS (fun w hw => hgd w (hS0 w hw)) hinj φ
  rw [hfun] at h
  simpa using h

theorem fdr_lintegral_conj {T : Set ℂ} (φ : ℂ → ℝ≥0∞) :
    ∫⁻ w in conj '' T, φ w = ∫⁻ y in T, φ (conj y) := by
  have himg : conj '' T = (fun z : ℂ => conj z) ⁻¹' T :=
    congrFun (Set.image_eq_preimage_of_inverse (f := fun z : ℂ => conj z)
      Complex.conj_conj Complex.conj_conj) T
  rw [himg, ← gzE_conj_measurePreserving.setLIntegral_comp_preimage_emb
    Complex.conjLIE.toHomeomorph.measurableEmbedding (fun y => φ (conj y)) T]
  simp only [Complex.conj_conj]

theorem fdr_lintegral_refl {S : Set ℂ} (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, z ≠ 0) (φ : ℂ → ℝ≥0∞) :
    ∫⁻ w in refl '' S, φ w =
      ∫⁻ z in S, ENNReal.ofReal (‖deriv (fun z : ℂ => z⁻¹) z‖ ^ 2) * φ (refl z) := by
  have hf : refl = fun z : ℂ => conj (z⁻¹) := funext fun z => by simp [refl]
  calc ∫⁻ w in refl '' S, φ w
      = ∫⁻ w in conj '' ((fun z : ℂ => z⁻¹) '' S), φ w := by rw [hf, Set.image_image]
    _ = ∫⁻ y in (fun z : ℂ => z⁻¹) '' S, φ (conj y) := fdr_lintegral_conj φ
    _ = _ := by
      rw [fdr_lintegral_inv hS hS0 (fun y => φ (conj y))]
      simp only [hf]

theorem fdr_lintegral_rho_refl {S : Set ℂ} (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, z ≠ 0) :
    ∫⁻ w in refl '' S, ENNReal.ofReal (rho w) = ∫⁻ z in S, ENNReal.ofReal (rho z) := by
  rw [fdr_lintegral_refl hS hS0]
  refine setLIntegral_congr_fun hS fun z hz => ?_
  have hρ : rho (refl z) = rho z⁻¹ := by simp [rho, refl]
  rw [hρ, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm, rho_inv_jacobian (hS0 z hz)]

private theorem fd_mob_zero_finite (g : SL2C) : {z : ℂ | mob g z = 0}.Finite := by
  have hnum : {z : ℂ | g 0 0 * z + g 0 1 = 0}.Finite := by
    by_cases h : g 0 0 = 0
    · have hb : g 0 1 ≠ 0 := by
        intro hb
        have hd := fd_det g
        rw [h, hb] at hd
        norm_num at hd
      have he : {z : ℂ | g 0 0 * z + g 0 1 = 0} = ∅ := by
        ext z
        simp [h, hb]
      rw [he]
      exact Set.finite_empty
    · refine (Set.finite_singleton (-g 0 1 / g 0 0)).subset ?_
      intro z hz
      simp only [mem_singleton_iff]
      have hz' : g 0 0 * z + g 0 1 = 0 := hz
      field_simp
      linear_combination hz'
  refine (hnum.union (fd_denom_finite g)).subset ?_
  intro z hz
  exact (div_eq_zero_iff.mp hz : g 0 0 * z + g 0 1 = 0 ∨ g 1 0 * z + g 1 1 = 0)

private theorem fd_ae_off_zero_orbit {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ) :
    ∀ᵐ z : ℂ ∂volume, ∀ g ∈ Γ, mob g z ≠ 0 := by
  let : DiscreteTopology Γ := hΓ.2
  let : Countable Γ := (fd_countable (Γ := Γ)).to_subtype
  have heach : ∀ g : Γ, ∀ᵐ z : ℂ ∂volume, mob g.val z ≠ 0 := fun g =>
    measure_eq_zero_iff_ae_notMem.mp ((fd_mob_zero_finite g.val).measure_zero volume)
  filter_upwards [ae_all_iff.mpr heach] with z hz
  intro g hg
  exact hz ⟨g, hg⟩

/-- The reverse of the source reflection construction. Only the zero
singleton is removed before reflecting a genuine disc domain. -/
theorem fdr_isFundDomain_refl_disc {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ)
    {F : Set ℂ} (hF : IsFundDomainD Γ F) : IsFundDomain Γ (refl '' (F \ {0})) := by
  have himg : refl '' (F \ {0}) = refl ⁻¹' (F \ {0}) :=
    congrFun (Set.image_eq_preimage_of_inverse refl_involutive refl_involutive) (F \ {0})
  have hext : MeasurableSet unitDiscExterior :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [himg]
    exact fdr_measurable_refl (hF.1.diff (measurableSet_singleton 0))
  · rintro _ ⟨w, hw, rfl⟩
    exact (refl_mem_exterior_iff (by simpa using hw.2)).mpr (hF.2.1 hw.1)
  · have hcov := (ae_restrict_iff' (measurableSet_ball : MeasurableSet unitDisc)).mp hF.2.2.1
    rw [ae_restrict_iff' hext]
    filter_upwards [ae_refl hcov, ae_refl (fd_ae_off_zero_orbit hΓ)] with z hz hzero hzE
    have hz0 : z ≠ 0 := fdr_ne_zero_of_exterior hzE
    obtain ⟨g, hg, hgF⟩ := hz ((refl_mem_disc_iff hz0).mpr hzE)
    refine ⟨g, hg, ?_⟩
    rw [himg, mem_preimage, ← fdr_mob_refl (hΓ.1 g hg) hz0]
    exact ⟨hgF, by simpa using hzero g hg⟩
  · intro g hg h hh hne
    have hae : ∀ᵐ z : ℂ ∂volume, z ∉ mob g ⁻¹' F ∩ mob h ⁻¹' F ∩ unitDisc :=
      measure_eq_zero_iff_ae_notMem.mp (hF.2.2.2 g hg h hh hne)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_refl hae] with z hz hzS
    obtain ⟨⟨hgF, hhF⟩, hzE⟩ := hzS
    have hz0 : z ≠ 0 := fdr_ne_zero_of_exterior hzE
    rw [himg, mem_preimage] at hgF hhF
    apply hz
    refine ⟨⟨?_, ?_⟩, (refl_mem_disc_iff hz0).mpr hzE⟩
    · change mob g (refl z) ∈ F
      rw [fdr_mob_refl (hΓ.1 g hg) hz0]
      exact hgF.1
    · change mob h (refl z) ∈ F
      rw [fdr_mob_refl (hΓ.1 h hh) hz0]
      exact hhF.1

theorem isFundDomain_fundDomain_of_exists {Γ : Subgroup SL2C}
    (h : ∃ F, IsFundDomain Γ F) : IsFundDomain Γ (fundDomain Γ) := by
  simpa only [fundDomain, dite_eq_left h] using h.choose_spec

theorem isFundDomainOn_fundDomainOn_of_exists {Γ : Subgroup SL2C} {D : Set ℂ}
    (h : ∃ F, IsFundDomainOn Γ D F) : IsFundDomainOn Γ D (fundDomainOn Γ D) := by
  simpa only [fundDomainOn, dite_eq_left h] using h.choose_spec

/-- The source's actual chosen exterior domain has the same hyperbolic
area as any supplied genuine disc domain, without taking its junk branch. -/
theorem hypArea_eq_discArea {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ)
    {F : Set ℂ} (hF : IsFundDomainD Γ F) :
    hypArea Γ = ∫⁻ z in F, ENNReal.ofReal (rho z) := by
  have hE := fdr_isFundDomain_refl_disc hΓ hF
  have hchosen := isFundDomain_fundDomain_of_exists ⟨_, hE⟩
  have hchosenD := fdr_isFundDomainD_refl hΓ hchosen
  have h0 : ∀ z ∈ fundDomain Γ, z ≠ 0 := fun z hz =>
    fdr_ne_zero_of_exterior (hchosen.2.1 hz)
  unfold hypArea
  rw [← fdr_lintegral_rho_refl hchosen.1 h0]
  exact fdD_lintegral_rho_independent hΓ hchosenD hF

theorem isCofinite_of_finiteDiscDomain {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ)
    {F : Set ℂ} (hF : IsFundDomainD Γ F)
    (harea : (∫⁻ z in F, ENNReal.ofReal (rho z)) < ⊤) : IsCofinite Γ := by
  refine ⟨hΓ, ?_⟩
  rw [hypArea_eq_discArea hΓ hF]
  exact harea

end TakhtajanTeo
