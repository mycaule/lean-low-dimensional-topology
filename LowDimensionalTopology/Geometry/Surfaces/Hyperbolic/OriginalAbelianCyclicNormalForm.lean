module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicCyclicHalfArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAbelianGeodesicCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicCentralizer
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel
public import LowDimensionalTopology.Geometry.DiscreteGroups.Elementary.DiscCyclicGroups
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeDisplacementBounds

/-! A genuine closed geodesic in an abelian surface determines a cyclic
hyperbolic normal form for the entire original group. Every other closed
geodesic has the same normalized axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups DiscreteGroups.Action

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}

theorem HyperbolicSurfaceModel.exists_hyperbolic_cyclic_generator_of_abelian
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (hcomm : ∀ f g : M.group, Commute f g) :
    ∃ f : M.group, M.group = Subgroup.zpowers f.val ∧ MobiusHyperbolic f.val := by
  let D := (originalHyperbolicDiscGroup M).asFuchsianDisc
  have hdisc : HasInvariantComplexDisc M.group :=
    ⟨extendedUnitDisc, extendedUnitDisc_isComplexOpenDisc, D.image_eq⟩
  have hn : ∀ f ∈ M.group, ¬MobiusElliptic f :=
    fun f hf he => M.no_elliptic f hf he.1 he
  have hcyc := discrete_abelian_noElliptic_invariantDisc_isCyclic M.group D.discrete hdisc hcomm hn
  obtain ⟨f, hf⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := M.group)).mp hcyc
  have hgen : M.group = Subgroup.zpowers f.val := by
    apply le_antisymm
    · intro g hg
      have hg' : (⟨g, hg⟩ : M.group) ∈ Subgroup.zpowers f := by rw [hf]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg'
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, by
        simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hn⟩
    · exact Subgroup.zpowers_le.mpr f.property
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, _hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  have hAm : discCayleyMobius A ∈ M.group :=
    M.cayley_conjugate_mem_group_of_deck A ((hΓ A).mp hAΓ)
  have hAH : MobiusHyperbolic (discCayleyMobius A) :=
    mobiusHyperbolic_conjugation_forward (realSLMobius A) cayleyMobius
      ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  have hfne : f.val ≠ 1 := by
    intro he
    have hmem : discCayleyMobius A ∈ Subgroup.zpowers (1 : complexMobiusGroup) := by
      rw [← he, ← hgen]
      exact hAm
    apply hAH.1.1
    simpa only [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] using hmem
  refine ⟨f, hgen, M.hyperbolic_of_commute_hyperbolic hAH f.property hfne ?_⟩
  exact congrArg Subtype.val (hcomm ⟨_, hAm⟩ f).eq

set_option backward.isDefEq.respectTransparency false in
private theorem normalized_chart_coordinate
    (M : HyperbolicSurfaceModel R) (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Q : complexMobiusGroup) (hQ : Q.val '' extendedUnitDisc = openHalfPlaneSet)
    (hQeq : Q = realSLMobius S * cayleyMobius⁻¹) (w : ℍ) :
    geometricHalfPlaneChart (originalHyperbolicDiscGroup M).asFuchsianDisc Q hQ
      (originalSLDiscCoordinate w) = S • w := by
  apply halfPlaneBoundaryPoint_injective
  change (((geometricHalfPlaneChart (originalHyperbolicDiscGroup M).asFuchsianDisc Q hQ
    (originalSLDiscCoordinate w) : ℍ) : ℂ) : ExtendedComplex) = _
  rw [geometricHalfPlaneChart_extended]
  have hcoe : (originalSLDiscCoordinate w).val =
      cayleyMobius.val (halfPlaneBoundaryPoint w) := by
    have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc w)
    change _ = cayleyMobius.val (((w : ℂ) : ExtendedComplex))
    rw [cayleyMobius_apply, extendedCayley_halfPlane]
    exact he
  rw [hcoe, hQeq]
  change (realSLMobius S * cayleyMobius⁻¹) •
    (cayleyMobius • halfPlaneBoundaryPoint w) = halfPlaneBoundaryPoint (S • w)
  rw [mul_smul, inv_smul_smul]
  change (realSLMobius S).val (((w : ℂ) : ExtendedComplex)) =
    (((S • w : ℍ) : ℂ) : ExtendedComplex)
  exact realSLMobius_action S w

set_option backward.isDefEq.respectTransparency false in
theorem HyperbolicSurfaceModel.exists_cyclic_normal_form_of_abelian
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (hcomm : ∀ f g : M.group, Commute f g) :
    ∃ (Q : complexMobiusGroup) (L : ℝ) (hQ : Q.val '' extendedUnitDisc = openHalfPlaneSet),
      0 < L ∧ Actions.subgroupConjugate Q M.group = Subgroup.zpowers (stableAxisDilation L) ∧
      ∀ (r : OriginalClosedGeodesic M) (z : extendedUnitDisc),
        M.discCover z ∈ range r.curve →
        (geometricHalfPlaneChart (originalHyperbolicDiscGroup M).asFuchsianDisc Q hQ z).re = 0 := by
  obtain ⟨f, hgen, hfH⟩ := M.exists_hyperbolic_cyclic_generator_of_abelian q hcomm
  obtain ⟨A, hAf, hAdeck⟩ := M.exists_deck_matrix_of_disc_group f
  have hAH : MobiusHyperbolic (realSLMobius A) := by
    apply (mobiusHyperbolic_conjugation _ cayleyMobius).mp
    change MobiusHyperbolic (discCayleyMobius A)
    rwa [hAf]
  have hA : realSLMobius A ≠ 1 := hAH.1.1
  have htA : 4 < (Matrix.trace A.val) ^ 2 := (realSLMobius_hyperbolic_iff A hA).mp hAH
  obtain ⟨S, t, ht, hSA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A hAH
  let Q := realSLMobius S * cayleyMobius⁻¹
  let L := 2 * t
  have hL : 0 < L := by dsimp [L]; linarith
  have hQ : Q.val '' extendedUnitDisc = openHalfPlaneSet := by
    change (fun z => (realSLMobius S).val (cayleyMobius.val.symm z)) '' extendedUnitDisc = _
    rw [← Set.image_image, ← cayleyMobius_image_openHalfPlane]
    rw [cayleyMobius.val.symm_image_image]
    exact realSLMobius_image_openHalfPlane S
  have hnormal : Q * f.val * Q⁻¹ = stableAxisDilation L := by
    rw [← hAf]
    have he : Q * discCayleyMobius A * Q⁻¹ = realSLMobius (S * A * S⁻¹) := by
      simp only [Q, discCayleyMobius, map_mul, map_inv]
      group
    rw [he, hSA]
    exact (realSLMobius_logDilation t).trans
      (realSLMobius_verticalDilation (Real.exp (2 * t)) (Real.exp_pos _))
  have hgroup : Actions.subgroupConjugate Q M.group = Subgroup.zpowers (stableAxisDilation L) := by
    rw [hgen]
    exact (MonoidHom.map_zpowers (MulAut.conj Q).toMonoidHom f.val).trans
      (congrArg Subgroup.zpowers hnormal)
  have hn : realSLMobius (S * A * S⁻¹) =
      mobiusScaling (Units.mk0 (Real.exp L : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero L))) := by
    rw [hSA, realSLMobius_logDilation, realSLMobius_verticalDilation]
  have haxis := hHyperbolicAxis_normalizer_carrier A hA htA S (Real.exp L)
    (Real.exp_pos _) (ne_of_gt (Real.one_lt_exp_iff.mpr hL)) hn
  refine ⟨Q, L, hQ, hL, hgroup, ?_⟩
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hc (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hBΓ : B ∈ Γ) :
      Commute (realSLMobius A) (realSLMobius B) := by
    have hBmem : discCayleyMobius B ∈ M.group :=
      M.cayley_conjugate_mem_group_of_deck B ((hΓ B).mp hBΓ)
    have h := congrArg Subtype.val (hcomm ⟨_, hAf ▸ f.property⟩ ⟨_, hBmem⟩).eq
    change discCayleyMobius A * discCayleyMobius B =
      discCayleyMobius B * discCayleyMobius A at h
    have hh := congrArg (fun g : complexMobiusGroup => cayleyMobius⁻¹ * g * cayleyMobius) h
    change realSLMobius A * realSLMobius B = realSLMobius B * realSLMobius A
    simpa only [discCayleyMobius, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
      inv_mul_cancel, mul_one] using hh
  intro r z hz
  obtain ⟨w, rfl⟩ := originalSLDiscCoordinate.surjective z
  change M.halfPlaneCover w ∈ range r.curve at hz
  obtain ⟨B, hBΓ, hcovB, hB, htB⟩ := r.exists_actual_hyperbolic_cover hp
  rw [r.trace_eq_axis_image_of_covers hp B hBΓ hB htB hcovB] at hz
  obtain ⟨v, hv, hvw⟩ := hz
  have heAxis := hyperbolicAxis_eq_of_projective_commute A B hA hB htA htB (hc B hBΓ)
  rw [← heAxis, haxis] at hv
  obtain ⟨C, hCΓ, hCw⟩ := (hp.2.2.2 v w).mp hvw
  have hslope := realSL_signedSlope_invariant_of_commute A C S hA htA (Real.exp L)
    (Real.exp_pos _) hn (hc C hCΓ) v
  rw [hCw, hv, zero_div] at hslope
  rw [normalized_chart_coordinate M S Q hQ rfl]
  exact (div_eq_zero_iff).mp hslope |>.resolve_right (S • w).im_pos.ne'

end LowDimensionalTopology.Geometry.Surfaces
