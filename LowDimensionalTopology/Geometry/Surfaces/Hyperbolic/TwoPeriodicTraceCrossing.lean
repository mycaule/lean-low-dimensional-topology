module

public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.Side.HyperbolicSideNecessity

/-!
# Crossing two different completed half-plane traces

The existing arbitrary connected-trace crossing theorem applies to two
independent traces with their own actual endpoint bounds. Real Möbius
transport gives the relative coordinate used for two lifted closed curves.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Topology UpperHalfPlane OnePoint Pointwise

namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius

/-- Transverse relative axes force two independent genuine traces to meet.
The traces have separate closedness, connectedness and endpoint witnesses;
no polygonality, shared parametrization or simple-curve premise is required. -/
theorem realSL_crossing_two_traces_intersect {S T : Set ℍ}
    (hSc : IsClosed S) (hSp : IsPreconnected S)
    (hzero : ((0 : ℂ) : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S))
    (hinfty : (∞ : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S))
    (hSboundary : closure (halfPlaneBoundaryPoint '' S) ∩ complexRealAxis ⊆
      ({((0 : ℂ) : ExtendedComplex), ∞} : Set ExtendedComplex))
    (hTc : IsClosed T) (hTp : IsPreconnected T)
    (hTzero : ((0 : ℂ) : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' T))
    (hTinfty : (∞ : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' T))
    (hTboundary : closure (halfPlaneBoundaryPoint '' T) ∩ complexRealAxis ⊆
      ({((0 : ℂ) : ExtendedComplex), ∞} : Set ExtendedComplex))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hprod : (A 0 0 * A 1 0) * (A 0 1 * A 1 1) < 0) :
    (S ∩ ((A • · : ℍ → ℍ) '' T)).Nonempty := by
  have ha : A 0 0≠0 := by intro he;rw [he] at hprod;norm_num at hprod
  have hb : A 0 1≠0 := by intro he;rw [he] at hprod;norm_num at hprod
  have hc : A 1 0≠0 := by intro he;rw [he] at hprod;norm_num at hprod
  have hd : A 1 1≠0 := by intro he;rw [he] at hprod;norm_num at hprod
  let x : ℝ := A 0 1/A 1 1
  let y : ℝ := A 0 0/A 1 0
  let c : ℂ := cayleyFormula (x:ℂ)
  let d : ℂ := cayleyFormula (y:ℂ)
  have hxy : x*y<0 := by
    have he : x*y=(A 0 0*A 1 0)*(A 0 1*A 1 1)/(A 1 0*A 1 1)^2 := by
      dsimp only [x,y]
      field_simp
    rw [he]
    exact div_neg_of_neg_of_pos hprod (sq_pos_of_ne_zero (mul_ne_zero hc hd))
  have himprod : c.im*d.im<0 := cayley_real_im_product_neg hxy
  have hci : c.im≠0 := by intro he;rw [he,zero_mul] at himprod;linarith
  have hdi : d.im≠0 := by intro he;rw [he,mul_zero] at himprod;linarith
  have hA0 : (realSLMobius A).val ((0:ℂ):ExtendedComplex)=((x:ℂ):ExtendedComplex) := axisSL_real_zero A hd
  have hAi : (realSLMobius A).val ∞=((y:ℂ):ExtendedComplex) := by
    rw [realSLMobius_real_infty,ite_eq_right hc]
  have hca : cayleyMobius.val ((realSLMobius A).val ((0:ℂ):ExtendedComplex))=(c:ExtendedComplex) := by
    rw [hA0]
    exact cayley_real_boundary x
  have hcb : cayleyMobius.val ((realSLMobius A).val ∞)=(d:ExtendedComplex) := by
    rw [hAi]
    exact cayley_real_boundary y
  have hccl : Complex.orthonormalBasisOneI.repr c ∈ closure (halfPlaneDiscPlane '' ((A • · : ℍ→ℍ) '' T)) :=
    halfPlaneDiscPlane_endpoint_mem_closure (realSL_trace_endpoint_mem_closure A hTzero) hca
  have hdcl : Complex.orthonormalBasisOneI.repr d ∈ closure (halfPlaneDiscPlane '' ((A • · : ℍ→ℍ) '' T)) :=
    halfPlaneDiscPlane_endpoint_mem_closure (realSL_trace_endpoint_mem_closure A hTinfty) hcb
  have ha0 : Complex.orthonormalBasisOneI.repr (-1) ∈ closure (halfPlaneDiscPlane '' S) :=
    halfPlaneDiscPlane_endpoint_mem_closure hzero cayley_zero_eq_neg_one
  have hai : cayleyMobius.val ∞=((1:ℂ):ExtendedComplex) := by rw [cayleyMobius_apply,extendedCayley_infty]
  have ha1 : Complex.orthonormalBasisOneI.repr 1 ∈ closure (halfPlaneDiscPlane '' S) :=
    halfPlaneDiscPlane_endpoint_mem_closure hinfty hai
  have hball (T : Set ℍ) : halfPlaneDiscPlane '' T ⊆ ball 0 1 := by
    rintro z ⟨w,_hw,rfl⟩
    rw [←halfPlaneDiscPlane_range]
    exact mem_range_self w
  have hconnA := hSp.image halfPlaneDiscPlane halfPlaneDiscPlane_isOpenEmbedding.continuous.continuousOn
  have hconnB := (hTp.image (A • · : ℍ→ℍ) (isometry_smul ℍ A).continuous.continuousOn).image
    halfPlaneDiscPlane halfPlaneDiscPlane_isOpenEmbedding.continuous.continuousOn
  have hcs : Complex.orthonormalBasisOneI.repr c ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,Complex.orthonormalBasisOneI.repr.norm_map]
    exact cayley_real_norm x
  have hds : Complex.orthonormalBasisOneI.repr d ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,Complex.orthonormalBasisOneI.repr.norm_map]
    exact cayley_real_norm y
  have hmeet : (closure (halfPlaneDiscPlane '' S) ∩
      closure (halfPlaneDiscPlane '' ((A • · : ℍ→ℍ) '' T))).Nonempty := by
    rcases mul_neg_iff.mp himprod with ⟨hcpos,hdneg⟩ | ⟨hcneg,hdpos⟩
    · exact PlaneCrossing.opposite_semicircle_traces_intersect hconnA hconnB
        (hball S) (hball _) ha0 ha1 hccl hdcl hcs hds
        (by simpa only [Complex.orthonormalBasisOneI.repr.symm_apply_apply] using hcpos)
        (by simpa only [Complex.orthonormalBasisOneI.repr.symm_apply_apply] using hdneg)
    · exact PlaneCrossing.opposite_semicircle_traces_intersect hconnA hconnB
        (hball S) (hball _) ha0 ha1 hdcl hccl hds hcs
        (by simpa only [Complex.orthonormalBasisOneI.repr.symm_apply_apply] using hdpos)
        (by simpa only [Complex.orthonormalBasisOneI.repr.symm_apply_apply] using hcneg)
  by_contra hnone
  have hdis : Disjoint S ((A • · : ℍ→ℍ) '' T) := Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
    hnone)
  have hSB := plane_trace_boundary_subset_of_native hSboundary cayley_zero_eq_neg_one hai
  have hTBnative : closure (halfPlaneBoundaryPoint '' ((A • · : ℍ→ℍ) ''
    T)) ∩ complexRealAxis ⊆
      ({(realSLMobius A).val ((0:ℂ):ExtendedComplex),(realSLMobius A).val ∞} : Set ExtendedComplex) := by
    rintro z ⟨hz,hzR⟩
    exact realSL_translated_trace_boundary_subset A hTboundary hz hzR
  have hTB := plane_trace_boundary_subset_of_native hTBnative hca hcb
  have hboundary : Disjoint (closure (halfPlaneDiscPlane '' S) ∩ sphere 0 1)
      (closure (halfPlaneDiscPlane '' ((A • · : ℍ→ℍ) '' T)) ∩ sphere 0 1) := by
    apply Set.disjoint_left.mpr
    intro z hzS hzT
    have him0 : (Complex.orthonormalBasisOneI.repr.symm z).im=0 := by
      rcases hSB hzS with rfl | rfl <;> simp
    have himne : (Complex.orthonormalBasisOneI.repr.symm z).im≠0 := by
      rcases hTB hzT with rfl | rfl
      · simpa only [Complex.orthonormalBasisOneI.repr.symm_apply_apply] using hci
      · simpa only [Complex.orthonormalBasisOneI.repr.symm_apply_apply] using hdi
    exact himne him0
  have hTd : IsClosed ((A • · : ℍ→ℍ) '' T) := (Homeomorph.smul A).isClosedMap T hTc
  have hdiscl := disjoint_plane_trace_closures hSc hTd hdis hboundary
  obtain ⟨z,hz,hz'⟩ := hmeet
  exact Set.disjoint_left.mp hdiscl hz hz'

/-- Disjoint original traces exclude transverse crossing of their relative
axes. Coincident axes are retained, as required for parallel representatives
of the same free class. -/
theorem realSL_axes_eq_or_disjoint_of_two_traces_disjoint {S T : Set ℍ}
    (hSc : IsClosed S) (hSp : IsPreconnected S)
    (hzero : ((0 : ℂ) : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S))
    (hinfty : (∞ : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S))
    (hSboundary : closure (halfPlaneBoundaryPoint '' S) ∩ complexRealAxis ⊆
      ({((0 : ℂ) : ExtendedComplex), ∞} : Set ExtendedComplex))
    (hTc : IsClosed T) (hTp : IsPreconnected T)
    (hTzero : ((0 : ℂ) : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' T))
    (hTinfty : (∞ : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' T))
    (hTboundary : closure (halfPlaneBoundaryPoint '' T) ∩ complexRealAxis ⊆
      ({((0 : ℂ) : ExtendedComplex), ∞} : Set ExtendedComplex))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdis : Disjoint S ((A • · : ℍ → ℍ) '' T)) :
    (A • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier =
        (HalfPlaneLine.vertical 0).carrier ∨
      Disjoint ((A • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier)
        (HalfPlaneLine.vertical 0).carrier := by
  by_cases he : (A • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier =
      (HalfPlaneLine.vertical 0).carrier
  · exact Or.inl he
  · right
    by_contra hmeet
    obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := Set.not_disjoint_iff.mp hmeet
    have hprod := axisSL_crossing_product_neg A he hw hz
    obtain ⟨z, hzS, hzT⟩ := realSL_crossing_two_traces_intersect
      hSc hSp hzero hinfty hSboundary hTc hTp hTzero hTinfty hTboundary A hprod
    exact Set.disjoint_left.mp hdis hzS hzT

end LowDimensionalTopology.Geometry.Fuchsian
