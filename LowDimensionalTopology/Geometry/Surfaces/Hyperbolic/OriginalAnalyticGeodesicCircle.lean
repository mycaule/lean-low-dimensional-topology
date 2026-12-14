module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticOpenChartComparison
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnalyticCuffGluing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardDilationFunnel

/-! Actual analytic annular coordinates around an original simple closed
geodesic, obtained from its full-period cyclic covering. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

private theorem exp_half_dilation_zpow (L : ℝ) (n : ℤ) :
    ((Real.exp (L / 2) : ℂ) ^ 2) ^ n = (Real.exp ((n : ℝ) * L) : ℂ) := by
  have hs : Real.exp (L / 2) ^ 2 = Real.exp L := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [← Complex.ofReal_pow, hs, Complex.ofReal_exp, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.exp_int_mul]

private theorem exists_normalized_cyclic_round_coordinate
    {Y : Type} [TopologicalSpace Y] {S : RiemannSurface Y}
    (N : HyperbolicSurfaceModel S) (B : PSL(2, ℝ)) (L : ℝ) (hL : 0 < L)
    (hfiber : ∀ z w : ℍ, N.halfPlaneCover z = N.halfPlaneCover w ↔
      ∃ n : ℤ, B • w = ((dilation (n * L) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z) :
    ∃ F : Y → ℂ, IsOpenEmbedding F ∧
      RiemannAnalyticMap S.toRiemannAtlas complexPlaneRiemannSurface.toRiemannAtlas F ∧
      Metric.sphere (0 : ℂ) 1 ⊆ range F ∧
      ∀ z : ℍ, ‖F (N.halfPlaneCover z)‖ = 1 ↔ (B • z).re = 0 := by
  obtain ⟨C, hC⟩ := QuotientGroup.mk_surjective B
  let lam := Real.exp (L / 2)
  have hlam : 1 < lam := Real.one_lt_exp_iff.mpr (by positivity)
  have hCF (z w : ℍ) : N.halfPlaneCover z = N.halfPlaneCover w ↔
      ∃ n : ℤ, ((C • w : ℍ) : ℂ) = ((lam : ℂ) ^ 2) ^ n * ((C • z : ℍ) : ℂ) := by
    rw [hfiber]
    apply exists_congr
    intro n
    rw [← hC]
    simp only [UpperHalfPlane.pslMk_smul]
    rw [UpperHalfPlane.ext_iff, coe_dilation_smul, ← exp_half_dilation_zpow L n]
  obtain ⟨a, ha, hcoord⟩ := N.annulusHomeomorph_of_SL_dilation_fibers C lam hlam hCF
  let rho := dilationAnnulusCoreRadius lam
  have hrho : 1 < rho := dilationAnnulusCoreRadius_one_lt hlam
  have hrho0 : 0 < rho := lt_trans zero_lt_one hrho
  have hrhone : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrho0.ne'
  let D : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (rho : ℂ)⁻¹ (inv_ne_zero hrhone)
  let F : Y → ℂ := fun y => D (a y).val
  have hFemb : IsOpenEmbedding F := D.isOpenEmbedding.comp
    ((LiZhongQC.isOpen_annulus 1 _).isOpenEmbedding_subtypeVal.comp a.isOpenEmbedding)
  have hDanalytic : RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas
      complexPlaneRiemannSurface.toRiemannAtlas D :=
    riemannAnalyticMap_of_contMDiff_ofManifold (contMDiff_const.mul contMDiff_id)
  have hcoea := complexPlaneRiemannSurface.toRiemannAtlas.liftLocalHomeomorph_projection_analytic
    (Subtype.val : LiZhongQC.annulus 1 (dilationAnnulusRadius lam) → ℂ)
    (LiZhongQC.isOpen_annulus 1 _).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hFa : RiemannAnalyticMap S.toRiemannAtlas complexPlaneRiemannSurface.toRiemannAtlas F :=
    hDanalytic.comp (hcoea.comp ha)
  have hnorm (y : Y) : ‖F y‖ = ‖(a y).val‖ / rho := by
    change ‖(rho : ℂ)⁻¹ * (a y).val‖ = _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrho0.le]
    ring
  refine ⟨F, hFemb, hFa, ?_, ?_⟩
  · intro w hw
    have hw1 : ‖w‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hw
    have hmul : ‖(rho : ℂ) * w‖ = rho := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrho0.le, hw1, mul_one]
    have hR : dilationAnnulusRadius lam = rho ^ 2 := (dilationAnnulusCoreRadius_sq lam).symm
    have hmem : (rho : ℂ) * w ∈ LiZhongQC.annulus 1 (dilationAnnulusRadius lam) := by
      change 1 < ‖(rho : ℂ) * w‖ ∧ ‖(rho : ℂ) * w‖ < _
      rw [hmul, hR]
      exact ⟨hrho, by nlinarith⟩
    refine ⟨a.symm ⟨(rho : ℂ) * w, hmem⟩, ?_⟩
    change (rho : ℂ)⁻¹ * (a (a.symm _)).val = w
    rw [a.apply_symm_apply, inv_mul_cancel_left₀ hrhone]
  · intro z
    rw [hnorm, div_eq_one_iff_eq hrho0.ne', hcoord,
      dilationAnnulusCoordinate_mem_core_iff hlam]
    rw [← hC]
    rfl


/-- Every actual simple closed geodesic has a genuine analytic annular
coordinate carrying the unit circle onto its unchanged original trace. -/
theorem OriginalClosedGeodesic.exists_analytic_round_chart
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ e : OpenPartialHomeomorph ℂ X,
      Metric.sphere (0 : ℂ) 1 ⊆ e.source ∧
      e '' Metric.sphere (0 : ℂ) 1 = range q.curve ∧
      (∀ c ∈ R.charts, AnalyticOnNhd ℂ (e.trans c) (e.trans c).source) ∧
      (∀ c ∈ R.charts, AnalyticOnNhd ℂ (c.symm.trans e.symm) (c.symm.trans e.symm).source) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, _hs, hfiber⟩ :=
    q.exists_canonical_collar_fibers_of_circle_injective hp hq
  let f : M.group := ⟨cayleyMobius * realSLMobius A * cayleyMobius⁻¹,
    M.cayley_conjugate_mem_group_of_deck A (fun z => LiZhongQC.s30a_p_smul hp hAΓ z)⟩
  let S := M.cyclicQuotientSurface f
  let N := M.cyclicQuotientModel f
  obtain ⟨B, hBaxis, hBfiber⟩ :=
    q.cyclic_normalized_axis_fibers_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨qc, hqcov, _hqperiod, _hqinj, hqlen⟩ :=
    q.exists_cyclic_core_of_covers hp A hAΓ hA ht hcov f rfl
  obtain ⟨ΓN, hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  have hAN : A ∈ ΓN := (hΓN A).mpr (M.cyclicQuotientModel_halfPlaneCover_deck A f rfl)
  have hqtrace := qc.trace_eq_axis_image_of_covers hpN A hAN hA ht hqcov
  obtain ⟨F, hFe, hFa, hFsource, hFnorm⟩ :=
    exists_normalized_cyclic_round_coordinate N B q.length.toReal q.length_toReal_pos hBfiber
  have hFcore (y : MobiusDomainQuotient (M.cyclicQuotientDomain f)) :
      ‖F y‖ = 1 ↔ y ∈ range qc.curve := by
    rw [hqtrace, hBaxis]
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := N.halfPlaneCover_surjective y
      exact ⟨z, (hFnorm z).mp hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hFnorm z).mpr hz
  obtain ⟨E, hE, hEtrace, _hElength⟩ :=
    q.cyclic_tube_homeomorph_of_covers hp A hAΓ hA ht hcov hfiber f rfl qc hqcov hqlen
  let V := qc.tubularNeighborhood (collarHalfWidth q.length.toReal)
  have hV : IsOpen V := qc.isOpen_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)
  let := show Nonempty V from ⟨qc.curve 0, qc.trace_subset_tubularNeighborhood _
    (collarHalfWidth_pos q.length_toReal_pos) (mem_range_self 0)⟩
  let T := S.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : V → _)
    hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hTa : RiemannAnalyticMap T S.toRiemannAtlas (Subtype.val : V → _) :=
    S.toRiemannAtlas.liftLocalHomeomorph_projection_analytic _ _
  let F₀ : V → ℂ := F ∘ Subtype.val
  let G₀ : V → X := M.cyclicQuotientProjection f ∘ Subtype.val
  have hEinv (y : V) : (E.symm y).val = G₀ y := by
    have h := hE (E.symm y)
    rw [E.apply_symm_apply] at h
    exact h.symm
  have hGe : IsOpenEmbedding G₀ := by
    have he : G₀ = (Subtype.val : q.tubularNeighborhood (collarHalfWidth q.length.toReal) → X) ∘
        E.symm := funext fun y => (hEinv y).symm
    rw [he]
    exact (q.isOpen_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)).isOpenEmbedding_subtypeVal.comp
      E.symm.isOpenEmbedding
  have hGea : RiemannAnalyticMap T R.toRiemannAtlas G₀ :=
    (M.cyclicQuotientProjection_analytic f).comp hTa
  have hFe₀ : IsOpenEmbedding F₀ := hFe.comp hV.isOpenEmbedding_subtypeVal
  have hFa₀ : RiemannAnalyticMap T complexPlaneRiemannSurface.toRiemannAtlas F₀ := hFa.comp hTa
  have hnorm (x : V) : ‖F₀ x‖ = 1 ↔ G₀ x ∈ range q.curve := by
    change ‖F x.val‖ = 1 ↔ _
    rw [hFcore]
    have hx : (E (E.symm x)).val ∈ range qc.curve ↔ (E.symm x).val ∈ range q.curve := by
      change E (E.symm x) ∈ {y | y.val ∈ range qc.curve} ↔ _
      rw [← hEtrace, E.injective.mem_set_image]
      rfl
    simpa only [E.apply_symm_apply, hEinv] using hx
  have hunit : Metric.sphere (0 : ℂ) 1 ⊆ range F₀ := by
    intro z hz
    obtain ⟨y, hy⟩ := hFsource hz
    have hy1 : ‖F y‖ = 1 := by
      rw [hy]
      simpa only [Metric.mem_sphere, dist_zero_right] using hz
    exact ⟨⟨y, qc.trace_subset_tubularNeighborhood _
      (collarHalfWidth_pos q.length_toReal_pos) ((hFcore y).mp hy1)⟩, hy⟩
  obtain ⟨e, hes, _het, hepoint, hea, heia⟩ :=
    exists_analytic_chart_of_open_embeddings T R.toRiemannAtlas F₀ G₀ hFe₀ hGe hFa₀ hGea
  refine ⟨e, hes ▸ hunit, ?_, hea, heia⟩
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := hunit hz
    rw [← hx, hepoint]
    apply (hnorm x).mp
    rw [hx]
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  · intro y hy
    let u : q.tubularNeighborhood (collarHalfWidth q.length.toReal) :=
      ⟨y, q.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos) hy⟩
    let x : V := E u
    have hxy : G₀ x = y := hE u
    refine ⟨F₀ x, ?_, (hepoint x).trans hxy⟩
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right]
    exact (hnorm x).mpr (hxy.symm ▸ hy)

end LowDimensionalTopology.Geometry.Surfaces
