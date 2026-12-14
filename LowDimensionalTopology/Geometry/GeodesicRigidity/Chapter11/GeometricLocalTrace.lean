module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter09.GeometricAdditionTrace
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilRealizations
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.LocalProjectiveConjugacy

public section
noncomputable section

open Set Metric Matrix Filter
open scoped UpperHalfPlane MatrixGroups Topology OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

private theorem finite_PSL_on_small_interval {r : ℝ} (hr : 0 < r) :
    ∃ l u : ℝ, l < u ∧ Icc l u ⊆ Ioo (-r) r ∧ ∀ᶠ g : PSL(2, ℝ) in 𝓝 1,
      ∀ x ∈ Ioo l u, ∃ y ∈ Ioo (-r) r,
        ProjectiveSpecialLinearGroup.toPGL g • (x : OnePoint ℝ) = (y : OnePoint ℝ) := by
  let v := fun p : Mat × ℝ => p.1.mulVec (param p.2)
  have hv : Continuous v := continuous_fst.matrix_mulVec (continuous_param.comp continuous_snd)
  have hc (i : Fin 2) : Continuous fun p => v p i := (continuous_apply i).comp hv
  have h₀ : v (1,0) 0 = 0 := by simp [v,param]
  have h₁ : v (1,0) 1 = 1 := by simp [v,param]
  have hn : v (1,0) 1 ≠ 0 := h₁.trans_ne one_ne_zero
  have hf := (hc 0).continuousAt.div (hc 1).continuousAt hn
  have hy : v (1,0) 0 / v (1,0) 1 ∈ Ioo (-r) r := by simp [h₀,h₁,hr]
  have hrect : {p | v p 1 ≠ 0 ∧ v p 0 / v p 1 ∈ Ioo (-r) r} ∈ 𝓝 (1,0) :=
    inter_mem ((isOpen_ne_fun (hc 1) continuous_const).mem_nhds hn)
      (hf.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy))
  obtain ⟨U,V,hU,hu,hV,hv₀,hUV⟩ := mem_nhds_prod_iff'.mp hrect
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp
    ((hV.inter isOpen_Ioo).mem_nhds ⟨hv₀,show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩⟩)
  have hJ : Icc (-d/2) (d/2) ⊆ ball (0 : ℝ) d := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  let W := (fun A : SL(2, ℝ) => (A : Mat)) ⁻¹' U
  let q : SL(2, ℝ) → PSL(2, ℝ) := QuotientGroup.mk
  have hopen : IsOpen (q '' W) := QuotientGroup.isOpenMap_coe _ (hU.preimage continuous_subtype_val)
  have hone : (1 : PSL(2, ℝ)) ∈ q '' W := ⟨1,hu,rfl⟩
  refine ⟨-d/2,d/2,by linarith,fun t ht => (hsub (hJ ht)).2,?_⟩
  filter_upwards [hopen.mem_nhds hone] with g hg
  obtain ⟨A,ha,rfl⟩ := hg
  intro x hx
  have hh := hUV (show ((A : Mat), x) ∈ U ×ˢ V from
    ⟨ha,(hsub (hJ (Ioo_subset_Icc_self hx))).1⟩)
  exact ⟨_,hh.2,toPGL_apply_of_projective_parameter (projective_action_parameter A x hh.1)⟩

theorem localPSL_of_return_branches {H : ℝ → ℝ} {I : Set ℝ}
    (h : ∀ᶠ g : PSL(2, ℝ) in 𝓝 1, ReturnBranchesOn H I g) :
    LocalPSLProjectiveConjugacy (fun t : I => (H t : OnePoint ℝ)) := by
  intro r hr hrI
  obtain ⟨l,u,hlu,hJ,hsmall⟩ := finite_PSL_on_small_interval hr
  refine ⟨l,u,hlu,hJ,?_⟩
  filter_upwards [h,hsmall] with g hg hs
  obtain ⟨P,hP,hp⟩ := hg
  let : Countable P := hP.to_subtype
  let : Inhabited (PGL(2, ℝ)) := ⟨1⟩
  obtain ⟨M,hM⟩ := countable_family_in_sequence (fun p : P => p.val)
  refine ⟨M,fun t ht => ?_⟩
  obtain ⟨y,hy,hy'⟩ := hs t ht
  obtain ⟨z,hz,p,hp',he⟩ := hp t (hrI (hJ (Ioo_subset_Icc_self ht)))
  have hzy : z = y := OnePoint.coe_injective (hz.symm.trans hy')
  rw [hzy] at he
  obtain ⟨n,hn⟩ := hM ⟨p,hp'⟩
  exact ⟨⟨y,hy⟩,hy',n,by rw [hn]; exact he⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {R' : RiemannSurface Y}
variable {S : HyperbolicSurfaceModel R} {T : HyperbolicSurfaceModel R'} {f : X → Y}
variable {L : HalfPlaneLine} {O : Set ℍ}

theorem GeometricAdditionTrace.localPSL (A : GeometricAdditionTrace S T f L O) :
    LocalPSLProjectiveConjugacy (fun t : ball (0 : ℝ) A.radius =>
      (A.chart.coord (A.lift t) : OnePoint ℝ)) :=
  localPSL_of_return_branches A.returns

theorem GeometricAdditionTrace.realizes (A : GeometricAdditionTrace S T f L O)
    (a : ℝ) (ha : a ∈ ball (0 : ℝ) A.ε) (b : ℝ) (hb : b ∈ ball (0 : ℝ) A.ε) :
    ∃ i : ℕ, realizesPencil (A.first i) (A.second i) (A.chart.coord (A.lift a))
      (A.chart.coord (A.lift b)) (A.chart.coord (A.lift (a+b))) := by
  obtain ⟨i,hd,he⟩ := A.pencils a ha b hb
  refine ⟨i,hd,?_⟩
  simpa only [matrixProjectivity, dite_eq_left hd, OnePoint.pglMk_smul,
    realPencilValue, affineMatrixPencil, Subfield.algebraMap_ofSubfield] using he

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
