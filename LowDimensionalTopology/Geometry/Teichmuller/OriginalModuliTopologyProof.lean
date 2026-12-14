module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliNormalAnalyticDefinition
public import LowDimensionalTopology.Geometry.Teichmuller.NativeModularOrbitMinimum
public import Mathlib.Topology.Bases

/-! Quotient and separation properties of the original moduli projection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "Q" => CompactGenusModuliSpace g
local notation "mT" => TeichmullerSpace.fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
local notation "π" => TeichmullerSpace.toCompactGenusModuli R hgenus
local notation "hfree" => @LiZhongQC.s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => TeichmullerSpace.bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp

theorem isOpenMap_toCompactGenusModuli :
    letI : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
    letI : TopologicalSpace (TeichmullerSpace.{0, 0} R) := (mT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    IsOpenMap π := by
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) := (mT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  have hquot := CompactGenusModuliSpace.isQuotientMap_toCompactGenusModuli R hg hgenus
  have hi (a : MappingClassGroup R) : Isometry (fun x : (TeichmullerSpace.{0, 0} R) => a • x) :=
    Isometry.of_dist_eq fun x y => TeichmullerSpace.fromQCDistance_smul R a x y
  intro U hU
  apply hquot.isOpen_preimage.mp
  have heq : π ⁻¹' (π '' U) = ⋃ a : MappingClassGroup R, (fun x : (TeichmullerSpace.{0, 0} R) => a • x) '' U := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨a, ha⟩ := (TeichmullerSpace.toCompactGenusModuli_eq_iff_exists_mappingClass hgenus y x).mp hyx
      exact mem_iUnion.mpr ⟨a, y, hy, ha⟩
    · intro hx
      obtain ⟨a, y, hy, hay⟩ := mem_iUnion.mp hx
      refine ⟨y, hy, ?_⟩
      exact (TeichmullerSpace.toCompactGenusModuli_eq_iff_exists_mappingClass hgenus y x).mpr ⟨a, hay⟩
  rw [heq]
  apply isOpen_iUnion
  intro a
  let e : (TeichmullerSpace.{0, 0} R) ≃ₜ (TeichmullerSpace.{0, 0} R) :=
    { toFun := fun x => a • x
      invFun := fun x => a⁻¹ • x
      left_inv := inv_smul_smul a
      right_inv := smul_inv_smul a
      continuous_toFun := (hi a).continuous
      continuous_invFun := (hi a⁻¹).continuous }
  exact e.isOpenMap U hU

theorem isQuotientMap_originalModuliBersProjection :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    Topology.IsQuotientMap (originalModuliBersProjection R hg hgenus hΓ hp) := by
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) := (mT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  exact (CompactGenusModuliSpace.isQuotientMap_toCompactGenusModuli R hg hgenus).comp
    (TeichmullerSpace.fromQCBersCoordinateHomeomorph R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp).symm.isQuotientMap

theorem isOpenMap_originalModuliBersProjection :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    IsOpenMap (originalModuliBersProjection R hg hgenus hΓ hp) := by
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) := (mT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  exact (isOpenMap_toCompactGenusModuli R hg hgenus).comp
    (TeichmullerSpace.fromQCBersCoordinateHomeomorph R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp).symm.isOpenMap

include hΓ hp in
theorem compactGenusModuli_secondCountableTopology :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    SecondCountableTopology Q := by
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) := (mT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  exact (show IsOpenQuotientMap (originalModuliBersProjection R hg hgenus hΓ hp) from
    ⟨(isQuotientMap_originalModuliBersProjection R hg hgenus hΓ hp).surjective,
      (isQuotientMap_originalModuliBersProjection R hg hgenus hΓ hp).continuous,
      isOpenMap_originalModuliBersProjection R hg hgenus hΓ hp⟩).secondCountableTopology

theorem compactGenusModuli_t2Space :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    T2Space Q := by
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) := (mT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  rw [t2Space_iff_nhds]
  intro x y hxy
  obtain ⟨a, rfl⟩ := TeichmullerSpace.toCompactGenusModuli_surjective R hgenus x
  obtain ⟨b, rfl⟩ := TeichmullerSpace.toCompactGenusModuli_surjective R hgenus y
  obtain ⟨χ, hχ⟩ := TeichmullerSpace.exists_minimizing_mappingClass R hg hgenus a b
  let d : ℝ := dist a (χ • b)
  have hd : 0 < d := by
    apply dist_pos.mpr
    intro hab
    apply hxy
    exact (TeichmullerSpace.toCompactGenusModuli_eq_iff_exists_mappingClass hgenus a b).mpr
      ⟨χ⁻¹, by rw [hab, inv_smul_smul]⟩
  have hmin (η : MappingClassGroup R) : d ≤ dist a (η • b) := by
    change TeichmullerSpace.fromQCDistance R a (χ • b) ≤ TeichmullerSpace.fromQCDistance R a (η • b)
    rw [hχ]
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨θ, rfl⟩; exact (dist_nonneg : 0 ≤ dist a (θ • b))⟩
    · exact mem_range_self η
  have hop := isOpenMap_toCompactGenusModuli R hg hgenus
  refine ⟨π '' ball a (d / 3), hop.image_mem_nhds (ball_mem_nhds a (div_pos hd (by norm_num))),
    π '' ball b (d / 3), hop.image_mem_nhds (ball_mem_nhds b (div_pos hd (by norm_num))), ?_⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨u, hu, huz⟩ ⟨v, hv, hvz⟩
  obtain ⟨η, hη⟩ := (TeichmullerSpace.toCompactGenusModuli_eq_iff_exists_mappingClass hgenus v u).mp
    (hvz.trans huz.symm)
  have htri := dist_triangle a u (η • b)
  have hiso : dist (η • v) (η • b) = dist v b :=
    TeichmullerSpace.fromQCDistance_smul R η v b
  have he : dist u (η • b) = dist v b := by rw [← hη, hiso]
  rw [he] at htri
  have hu' := mem_ball.mp hu
  have hv' := mem_ball.mp hv
  have hmin' := hmin η
  rw [dist_comm u a] at hu'
  linarith

theorem originalModuliAmbientProjection_of_mem (z : Fin (3 * g - 3) → ℂ)
    (hz : z ∈ range Bers) :
    originalModuliAmbientProjection R hg hgenus hΓ hp z =
      originalModuliBersProjection R hg hgenus hΓ hp ⟨z, hz⟩ := by
  classical
  exact dite_eq_left hz

theorem map_nhds_originalModuliAmbientProjection (z : Fin (3 * g - 3) → ℂ)
    (hz : z ∈ range Bers) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    Filter.map (originalModuliAmbientProjection R hg hgenus hΓ hp) (𝓝 z) =
      𝓝 (originalModuliAmbientProjection R hg hgenus hΓ hp z) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  have hD := TeichmullerSpace.isOpen_range_bersCoordinates R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp
  have heq : originalModuliAmbientProjection R hg hgenus hΓ hp ∘
      ((↑) : range Bers → (Fin (3 * g - 3) → ℂ)) =
      originalModuliBersProjection R hg hgenus hΓ hp := by
    funext w
    exact originalModuliAmbientProjection_of_mem R hg hgenus hΓ hp w.val w.property
  rw [← hD.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hz⟩, Filter.map_map, heq,
    originalModuliAmbientProjection_of_mem R hg hgenus hΓ hp z hz]
  exact (isOpenMap_originalModuliBersProjection R hg hgenus hΓ hp).map_nhds_eq
    (isQuotientMap_originalModuliBersProjection R hg hgenus hΓ hp).continuous.continuousAt

theorem continuousAt_originalModuliAmbientProjection (z : Fin (3 * g - 3) → ℂ)
    (hz : z ∈ range Bers) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ContinuousAt (originalModuliAmbientProjection R hg hgenus hΓ hp) z := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  exact (map_nhds_originalModuliAmbientProjection R hg hgenus hΓ hp z hz).le

end LowDimensionalTopology.Geometry.Teichmuller
