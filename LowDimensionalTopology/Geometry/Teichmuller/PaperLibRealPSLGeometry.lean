/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.UpperHalfPlaneProjectiveAutomorphisms
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegions.CanonicalReconstruction
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.HyperbolicProducts
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.NativeFuchsianPolygons
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes

/-! The actual projective real action used by the standard pants tiling
embeds faithfully into the project's geometric Möbius group. Discrete
native PSL subgroups produce genuine original half-plane Fuchsian data.
The action agrees pointwise on the whole original upper half-plane.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups

/-- The unchanged real projective action as actual sphere Möbius maps. -/
def paperLibRealPSLMobiusHom : PSL(2, ℝ) →* complexMobiusGroup :=
  QuotientGroup.lift (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℝ)) realSLMobius (by
    intro A hA
    rw [MonoidHom.mem_ker]
    rcases (realSL_mem_center_iff_sign A).mp hA with rfl | rfl
    · exact map_one _
    · rw [realSLMobius_neg, map_one])

theorem paperLibRealPSLMobiusHom_mk (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    paperLibRealPSLMobiusHom (QuotientGroup.mk A) = realSLMobius A := rfl

/-- The projective quotient loses precisely the same scalar signs in
both geometric realizations, so the bridge is faithful. -/
theorem paperLibRealPSLMobiusHom_injective : Function.Injective paperLibRealPSLMobiusHom := by
  intro g h hgh
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective h
  change realSLMobius A = realSLMobius B at hgh
  rcases (realSLMobius_eq_iff_sign A B).mp hgh with he | he
  · exact congrArg QuotientGroup.mk he.symm
  · rw [he, Matrix.ProjectiveSpecialLinearGroup.mk_neg]

/-- The whole actual finite-point action agrees, rather than only the
fixed endpoints or the selected cuff axes. -/
theorem paperLibRealPSLMobiusHom_action (g : PSL(2, ℝ)) (z : ℍ) :
    (paperLibRealPSLMobiusHom g).val (halfPlaneBoundaryPoint z) =
      halfPlaneBoundaryPoint (g • z) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  rw [paperLibRealPSLMobiusHom_mk, UpperHalfPlane.pslMk_smul]
  exact realSLMobius_action A z

theorem paperLibRealPSLMobiusHom_preserves (g : PSL(2, ℝ)) :
    (paperLibRealPSLMobiusHom g).val '' openHalfPlaneSet = openHalfPlaneSet := by
  rw [← halfPlaneBoundaryPoint_range, ← range_comp]
  have he : (paperLibRealPSLMobiusHom g).val ∘ halfPlaneBoundaryPoint =
      halfPlaneBoundaryPoint ∘ fun z : ℍ => g • z :=
    funext (paperLibRealPSLMobiusHom_action g)
  have hsurj : Function.Surjective (fun z : ℍ => g • z) :=
    fun z => ⟨g⁻¹ • z, smul_inv_smul g z⟩
  rw [he, range_comp, hsurj.range_eq, image_univ]

/-- Native projective hyperbolicity is the same actual geometric
hyperbolicity in the original sphere action. -/
theorem paperLibRealPSLMobiusHom_hyperbolic (g : PSL(2, ℝ))
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) :
    MobiusHyperbolic (paperLibRealPSLMobiusHom g) := by
  obtain ⟨σ, t, ht, rfl⟩ := (TauCeti.UpperHalfPlane.isHyperbolic_def g).mp hg
  rw [map_mul, map_mul, map_inv, paperLibRealPSLMobiusHom_mk]
  apply mobiusHyperbolic_conjugation_forward
  let A := Matrix.SpecialLinearGroup.dilation t
  have htrace : Matrix.trace A.val = 2 * Real.cosh (t / 2) := by
    change Matrix.trace (Matrix.SpecialLinearGroup.dilation t).val = _
    rw [Matrix.SpecialLinearGroup.coe_dilation, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.cosh_eq]
    ring
  have hc : 1 < Real.cosh (t / 2) := Real.one_lt_cosh.mpr (by linarith)
  have hgt : 4 < (Matrix.trace A.val) ^ 2 := by rw [htrace]; nlinarith
  have hne : realSLMobius A ≠ 1 := by
    intro he
    have hh := hSL_trace_sq_of_projection_one A he
    linarith
  exact (realSLMobius_hyperbolic_iff A hne).mpr hgt

/-- The exact source native subgroup as the very same geometric maps. -/
def paperLibRealPSLMobiusGroup (Γ : Subgroup PSL(2, ℝ)) : Subgroup complexMobiusGroup :=
  Γ.map paperLibRealPSLMobiusHom

def paperLibRealPSLMobiusGroupEquiv (Γ : Subgroup PSL(2, ℝ)) :
    Γ ≃* paperLibRealPSLMobiusGroup Γ :=
  Γ.equivMapOfInjective paperLibRealPSLMobiusHom paperLibRealPSLMobiusHom_injective

theorem paperLibRealPSLMobiusGroupEquiv_val (Γ : Subgroup PSL(2, ℝ)) (g : Γ) :
    (paperLibRealPSLMobiusGroupEquiv Γ g).val = paperLibRealPSLMobiusHom g.val := rfl

/-- Actual native proper discontinuity supplies the original sphere
compact-hit condition; no discreteness certificate is supplied by a caller. -/
theorem paperLibRealPSLMobiusGroup_discontinuous
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    IsMobiusDiscontinuousOn (paperLibRealPSLMobiusGroup Γ) openHalfPlaneSet := by
  intro K hK hKU
  let E : ℍ → ExtendedComplex := halfPlaneBoundaryPoint
  let L : Set ℍ := E ⁻¹' K
  have hL : IsCompact L :=
    halfPlaneBoundaryPoint_isOpenEmbedding.isEmbedding.isInducing.isCompact_preimage' hK
      (by rwa [halfPlaneBoundaryPoint_range])
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hL hL
  let e := paperLibRealPSLMobiusGroupEquiv Γ
  apply (hfin.image e).subset
  rintro g ⟨y, ⟨x, hxK, hxy⟩, hyK⟩
  obtain ⟨γ, rfl⟩ := e.surjective g
  refine ⟨γ, ?_, rfl⟩
  obtain ⟨u, hu⟩ := mem_range.mpr
    (show x ∈ range E by simpa only [E, halfPlaneBoundaryPoint_range] using hKU hxK)
  have hgu : E ((γ : PSL(2, ℝ)) • u) = y := by
    change halfPlaneBoundaryPoint ((γ : PSL(2, ℝ)) • u) = y
    change halfPlaneBoundaryPoint u = x at hu
    change (paperLibRealPSLMobiusHom γ.val).val x = y at hxy
    rw [← paperLibRealPSLMobiusHom_action, hu]
    exact hxy
  exact ⟨(γ : PSL(2, ℝ)) • u, ⟨u, by simpa only [L, mem_preimage, hu] using hxK, rfl⟩,
    by simpa only [L, mem_preimage, hgu] using hyK⟩

/-- The source discrete native group gives genuine original half-plane
Fuchsian data and hence the existing real Cayley-disc model. -/
theorem paperLibRealPSLHalfPlaneData
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    HalfPlaneFuchsianGroup (paperLibRealPSLMobiusGroup Γ) where
  preserves g := by
    obtain ⟨γ, _hγ, hγg⟩ := g.property
    rw [← hγg]
    exact paperLibRealPSLMobiusHom_preserves γ
  discrete := isMobiusDiscontinuousOn_invariant_discrete _ openHalfPlaneSet
    (fun g z hz => by
      obtain ⟨γ, hγ, hγg⟩ := g.property
      change g.val.val z ∈ openHalfPlaneSet
      rw [← hγg, ← paperLibRealPSLMobiusHom_preserves γ]
      exact mem_image_of_mem _ hz)
    ⟨halfPlaneBoundaryPoint UpperHalfPlane.I, by
      rw [← halfPlaneBoundaryPoint_range]
      exact mem_range_self _⟩
    (paperLibRealPSLMobiusGroup_discontinuous Γ)

end LowDimensionalTopology.Geometry.Teichmuller
