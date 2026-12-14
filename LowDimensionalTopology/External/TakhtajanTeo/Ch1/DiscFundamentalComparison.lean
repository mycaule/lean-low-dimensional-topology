/-
Selected full proofs from xiaodaonaoyangyang-prog/takhtajan_teo_wp,
TakhtajanTeo/Ch1/FundDomainDisc.lean,
TakhtajanTeo/Ch1/FundDomainReflect.lean and
TakhtajanTeo/Ch1/ResolventGammaMass.lean, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
The unchanged source disc predicate and action-image indexing retain the
ineffective signs exactly once. Broad resolvent imports are unnecessary.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFundamentalCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

/-- The source disc fundamental-domain predicate, definitionally the existing one. -/
abbrev IsFundDomainD (Γ : Subgroup SL2C) (F : Set ℂ) : Prop :=
  IsFundDomainOn Γ unitDisc F

theorem fdD_denom_ne {g : SL2C} (hg : IsSU11 g) {z : ℂ} (hz : ‖z‖ < 1) :
    g 1 0 * z + g 1 1 ≠ 0 := by
  intro h0
  have h := fd_su11_identity hg z
  rw [h0, norm_zero] at h
  nlinarith [sq_nonneg ‖g 0 0 * z + g 0 1‖, norm_nonneg z]

theorem fdD_mob_lt {g : SL2C} (hg : IsSU11 g) {z : ℂ} (hz : ‖z‖ < 1) : ‖mob g z‖ < 1 := by
  have hD := fdD_denom_ne hg hz
  have h := fd_su11_identity hg z
  have hn : 0 < ‖g 1 0 * z + g 1 1‖ := norm_pos_iff.mpr hD
  unfold mob
  rw [norm_div, div_lt_one hn]
  by_contra hcon
  have h1 : ‖g 1 0 * z + g 1 1‖ ≤ ‖g 0 0 * z + g 0 1‖ := not_lt.mp hcon
  nlinarith [mul_self_le_mul_self hn.le h1, norm_nonneg z]

theorem fdD_tile_lintegral {F : Set ℂ} (hFm : MeasurableSet F) (hFe : F ⊆ unitDisc)
    (g : SL2C) (hg : IsSU11 g) (ψ : ℂ → ℝ≥0∞) :
    ∫⁻ z in {z : ℂ | ‖z‖ < 1 ∧ mob g z ∈ F}, ψ z =
      ∫⁻ w in F, ENNReal.ofReal (‖deriv (mob g⁻¹) w‖ ^ 2) * ψ (mob g⁻¹ w) := by
  set s : Set ℂ := F ∩ {w | (g⁻¹ : SL2C) 1 0 * w + (g⁻¹ : SL2C) 1 1 ≠ 0} with hs
  have hsm : MeasurableSet s := hFm.inter (fd_measurableSet_gen g⁻¹)
  have hgen : ∀ w ∈ s, (g⁻¹ : SL2C) 1 0 * w + (g⁻¹ : SL2C) 1 1 ≠ 0 := fun w hw => hw.2
  have hleft : ∀ w ∈ s, mob g (mob g⁻¹ w) = w ∧ (g : SL2C) 1 0 * mob g⁻¹ w + g 1 1 ≠ 0 := by
    intro w hw
    have := fd_inv_step g⁻¹ (hgen w hw)
    rw [inv_inv] at this
    exact ⟨this.2, this.1⟩
  have hinj : InjOn (mob g⁻¹) s := fun w1 h1 w2 h2 h => by
    rw [← (hleft w1 h1).1, ← (hleft w2 h2).1, h]
  have himg : mob g⁻¹ '' s = {z : ℂ | ‖z‖ < 1 ∧ mob g z ∈ F} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hFe hw.1)
      refine ⟨?_, by rw [(hleft w hw).1]; exact hw.1⟩
      exact fdD_mob_lt (isSU11_inv hg) hw1
    · rintro ⟨hz, hzF⟩
      have hDg : g 1 0 * z + g 1 1 ≠ 0 := fdD_denom_ne hg hz
      obtain ⟨hDi, hback⟩ := fd_inv_step g hDg
      exact ⟨mob g z, ⟨hzF, hDi⟩, hback⟩
  rw [← himg, fd_lintegral_image g⁻¹ hsm hgen hinj ψ]
  refine setLIntegral_congr ?_
  have hnull : volume {w : ℂ | (g⁻¹ : SL2C) 1 0 * w + (g⁻¹ : SL2C) 1 1 = 0} = 0 :=
    (fd_denom_finite g⁻¹).measure_zero volume
  have : ∀ᵐ w ∂volume, w ∉ {w : ℂ | (g⁻¹ : SL2C) 1 0 * w + (g⁻¹ : SL2C) 1 1 = 0} :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  refine eventuallyEqSet_iff.mpr ?_
  filter_upwards [this] with w hw
  have hw' : (g⁻¹ : SL2C) 1 0 * w + (g⁻¹ : SL2C) 1 1 ≠ 0 := hw
  exact ⟨fun h => h.1, fun h => ⟨h, hw'⟩⟩

theorem fdD_unfold {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ) {F : Set ℂ} (hF : IsFundDomainD Γ F)
    (ψ : ℂ → ℝ≥0∞) :
    ∫⁻ w in unitDisc, ψ w =
      ∑' a : (fun g : SL2C => mob g) '' (Γ : Set SL2C),
        ∫⁻ w in F, ENNReal.ofReal (‖deriv (a : ℂ → ℂ) w‖ ^ 2) * ψ ((a : ℂ → ℂ) w) := by
  classical
  let : DiscreteTopology Γ := hΓ.2
  set A := (fun g : SL2C => mob g) '' (Γ : Set SL2C) with hA
  let : Countable A := (fd_countable (Γ := Γ)).image _ |>.to_subtype
  have hext : MeasurableSet unitDisc := measurableSet_ball
  let S : A → Set ℂ := fun b => {z | ‖z‖ < 1 ∧ (b : ℂ → ℂ) z ∈ F}
  have hSm : ∀ b, MeasurableSet (S b) := by
    rintro ⟨_, g, hg, rfl⟩
    exact (measurableSet_lt measurable_norm measurable_const).inter ((fd_measurable_mob g) hF.1)
  have hcover : unitDisc =ᵐ[volume] ⋃ b, S b := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [(ae_restrict_iff' hext).mp hF.2.2.1] with z hz
    constructor
    · intro hz1
      obtain ⟨g, hg, hF'⟩ := hz hz1
      exact mem_iUnion.mpr ⟨⟨mob g, g, hg, rfl⟩, mem_ball_zero_iff.mp hz1, hF'⟩
    · intro h
      obtain ⟨b, hb⟩ := mem_iUnion.mp h
      exact mem_ball_zero_iff.mpr hb.1
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) S) := by
    rintro ⟨_, g, hg, rfl⟩ ⟨_, h, hh, rfl⟩ hne
    have : mob g ≠ mob h := fun e => hne (Subtype.ext e)
    refine measure_mono_null (t := mob g ⁻¹' F ∩ mob h ⁻¹' F ∩ unitDisc) ?_ (hF.2.2.2 g hg h hh this)
    intro z hz
    exact ⟨⟨hz.1.2, hz.2.2⟩, mem_ball_zero_iff.mpr hz.1.1⟩
  let rep : A → SL2C := fun b => Classical.choose b.2
  have hrep : ∀ b : A, rep b ∈ Γ ∧ mob (rep b) = b.1 := fun b => Classical.choose_spec b.2
  let ι : A → A := fun b => ⟨mob (rep b)⁻¹, (rep b)⁻¹, Γ.inv_mem (hrep b).1, rfl⟩
  have hιι : Function.Involutive ι := by
    intro b
    apply Subtype.ext
    show mob (rep (ι b))⁻¹ = b.1
    have h1 : mob (rep b)⁻¹ = mob (rep (ι b)) := ((hrep (ι b)).2).symm
    rcases fd_mob_eq h1 with h | h
    · rw [h, inv_inv]; exact (hrep b).2
    · rw [h, fd_inv_neg, inv_inv, fd_mob_neg]; exact (hrep b).2
  let e : A ≃ A := hιι.toPerm
  calc ∫⁻ w in unitDisc, ψ w = ∫⁻ w in ⋃ b, S b, ψ w := setLIntegral_congr hcover
    _ = ∑' b, ∫⁻ w in S b, ψ w :=
        lintegral_iUnion₀ (fun b => (hSm b).nullMeasurableSet) hdisj ψ
    _ = ∑' b : A, ∫⁻ w in F, ENNReal.ofReal (‖deriv ((ι b : A) : ℂ → ℂ) w‖ ^ 2) *
          ψ (((ι b : A) : ℂ → ℂ) w) := by
        refine tsum_congr fun b => ?_
        have hS : S b = {z : ℂ | ‖z‖ < 1 ∧ mob (rep b) z ∈ F} := by
          ext z; simp only [S, mem_ofPred_eq, (hrep b).2]
        rw [hS]
        exact fdD_tile_lintegral hF.1 hF.2.1 (rep b) (hΓ.1 _ (hrep b).1) ψ
    _ = ∑' a : A, ∫⁻ w in F, ENNReal.ofReal (‖deriv (a : ℂ → ℂ) w‖ ^ 2) * ψ ((a : ℂ → ℂ) w) :=
        e.tsum_eq (fun a : A => ∫⁻ w in F, ENNReal.ofReal (‖deriv (a : ℂ → ℂ) w‖ ^ 2) * ψ ((a : ℂ → ℂ) w))

theorem fdqD_partition_cover {ι : Type*} {Γ : Subgroup SL2C} {F G : Set ℂ}
    (hFe : F ⊆ unitDisc) (hG : IsFundDomainD Γ G) (r : ι → SL2C)
    (hsurj : ∀ g ∈ Γ, ∃ i, mob (r i) = mob g) :
    F =ᵐ[volume] ⋃ i, F ∩ mob (r i) ⁻¹' G := by
  have hext : MeasurableSet unitDisc :=
    measurableSet_ball
  apply eventuallyEqSet_iff.mpr
  filter_upwards [(ae_restrict_iff' hext).mp hG.2.2.1] with w hw
  constructor
  · intro hwF
    obtain ⟨g, hg, hgw⟩ := hw (hFe hwF)
    obtain ⟨i, hi⟩ := hsurj g hg
    exact mem_iUnion.mpr ⟨i, hwF, by simpa only [mem_preimage, hi] using hgw⟩
  · intro hwU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwU
    exact hi.1

theorem fdqD_partition_disjoint {ι : Type*} {Γ : Subgroup SL2C} {F G : Set ℂ}
    (hFe : F ⊆ unitDisc) (hG : IsFundDomainD Γ G) (r : ι → SL2C)
    (hr : ∀ i, r i ∈ Γ) (hinj : Function.Injective (fun i => mob (r i))) :
    Pairwise (Function.onFun (AEDisjoint volume) (fun i => F ∩ mob (r i) ⁻¹' G)) := by
  intro i j hij
  have hne : mob (r i) ≠ mob (r j) := fun heq => hij (hinj heq)
  apply measure_mono_null (t := mob (r i) ⁻¹' G ∩ mob (r j) ⁻¹' G ∩ unitDisc)
    _ (hG.2.2.2 (r i) (hr i) (r j) (hr j) hne)
  intro w hw
  exact ⟨⟨hw.1.2, hw.2.2⟩, hFe hw.1.1⟩

theorem fdqD_partition_measure {ι : Type*} [Countable ι] {Γ : Subgroup SL2C} {F G : Set ℂ}
    (hFm : MeasurableSet F) (hFe : F ⊆ unitDisc) (hG : IsFundDomainD Γ G)
    (r : ι → SL2C) (hr : ∀ i, r i ∈ Γ)
    (hsurj : ∀ g ∈ Γ, ∃ i, mob (r i) = mob g)
    (hinj : Function.Injective (fun i => mob (r i))) :
    volume.restrict F = Measure.sum (fun i => volume.restrict (F ∩ mob (r i) ⁻¹' G)) := by
  exact (Measure.restrict_congr_set (fdqD_partition_cover hFe hG r hsurj)).trans
    (Measure.restrict_iUnion_ae (fdqD_partition_disjoint hFe hG r hr hinj)
      (fun i => (hFm.inter ((fd_measurable_mob (r i)) hG.1)).nullMeasurableSet))

theorem gam_mob_deriv {g : SL2C} {w : ℂ}
    (hD : g 1 0 * w + g 1 1 ≠ 0) :
    deriv (mob g) w = 1 / (g 1 0 * w + g 1 1) ^ 2 := by
  have h := hasDerivAt_mobius (a := g 0 0) (b := g 0 1) hD
  rw [fd_det g] at h
  exact h.deriv

theorem gam_rho_mob_jacobian {g : SL2C} (hg : IsSU11 g) {w : ℂ}
    (hD : g 1 0 * w + g 1 1 ≠ 0) :
    rho (mob g w) * ‖deriv (mob g) w‖ ^ 2 = rho w := by
  have hn : ‖g 1 0 * w + g 1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hD
  rw [gam_mob_deriv hD, norm_div, norm_one, norm_pow]
  unfold rho
  rw [su11_one_sub_norm_mob g hg w hD]
  field_simp

theorem fdD_lintegral_rho_independent {Γ : Subgroup SL2C} (hΓ : IsFuchsian Γ) {F G : Set ℂ}
    (hF : IsFundDomainD Γ F) (hG : IsFundDomainD Γ G) :
    ∫⁻ z in F, ENNReal.ofReal (rho z) = ∫⁻ z in G, ENNReal.ofReal (rho z) := by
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
  have hDm : MeasurableSet unitDisc := measurableSet_ball
  let ψ : ℂ → ℝ≥0∞ := G.indicator fun z => ENNReal.ofReal (rho z)
  have hU := fdD_unfold hΓ hF ψ
  have hL : ∫⁻ w in unitDisc, ψ w = ∫⁻ z in G, ENNReal.ofReal (rho z) := by
    rw [lintegral_indicator hG.1, Measure.restrict_restrict hG.1, inter_eq_left.mpr hG.2.1]
  have hterm : ∀ a : A, ∫⁻ w in F, ENNReal.ofReal (‖deriv (a : ℂ → ℂ) w‖ ^ 2) * ψ ((a : ℂ → ℂ) w) =
      ∫⁻ w in F ∩ (a : ℂ → ℂ) ⁻¹' G, ENNReal.ofReal (rho w) := by
    rintro ⟨_, g, hg, rfl⟩
    have hgm : MeasurableSet (mob g ⁻¹' G) := (fd_measurable_mob g) hG.1
    have hpt : ∀ w ∈ F, ENNReal.ofReal (‖deriv (mob g) w‖ ^ 2) * ψ (mob g w) =
        (mob g ⁻¹' G).indicator (fun w => ENNReal.ofReal (rho w)) w := by
      intro w hw
      have hD := fdD_denom_ne (hΓ.1 g hg) (mem_ball_zero_iff.mp (hF.2.1 hw))
      by_cases hwG : mob g w ∈ G
      · have hwG' : w ∈ mob g ⁻¹' G := hwG
        simp only [ψ, indicator_of_mem hwG, indicator_of_mem hwG']
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm, gam_rho_mob_jacobian (hΓ.1 g hg) hD]
      · have hwG' : w ∉ mob g ⁻¹' G := hwG
        simp only [ψ, indicator_of_notMem hwG, indicator_of_notMem hwG', mul_zero]
    rw [setLIntegral_congr_fun hF.1 hpt, lintegral_indicator hgm, Measure.restrict_restrict hgm,
      inter_comm]
  have hμ := fdqD_partition_measure hF.1 hF.2.1 hG r (fun a => (hr a).1) ho hi
  calc ∫⁻ z in F, ENNReal.ofReal (rho z)
      = ∫⁻ z, ENNReal.ofReal (rho z) ∂(Measure.sum
          (fun i : A => volume.restrict (F ∩ mob (r i) ⁻¹' G))) := by rw [← hμ]
    _ = ∑' a : A, ∫⁻ z in F ∩ mob (r a) ⁻¹' G, ENNReal.ofReal (rho z) := lintegral_sum_measure _ _
    _ = ∑' a : A, ∫⁻ z in F ∩ (a : ℂ → ℂ) ⁻¹' G, ENNReal.ofReal (rho z) := by
        refine tsum_congr fun a => ?_
        rw [(hr a).2]
    _ = ∑' a : A, ∫⁻ w in F, ENNReal.ofReal (‖deriv (a : ℂ → ℂ) w‖ ^ 2) * ψ ((a : ℂ → ℂ) w) :=
        tsum_congr fun a => (hterm a).symm
    _ = ∫⁻ w in unitDisc, ψ w := hU.symm
    _ = _ := hL

end TakhtajanTeo
