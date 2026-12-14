module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedBoundaryData
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual small smooth coordinate disks around finitely many specified
points of the original surface, with disjoint closed images. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces

/-- The same original complex charts form a real smooth atlas. -/
theorem RiemannAtlas.isRealSmoothManifold
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X) :
    letI := A.toChartedSpace
    IsManifold 𝓘(ℝ, ℂ) ∞ X := by
  let := A.toChartedSpace
  apply isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ X
  intro e f he hf
  have h : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source :=
    ((A.compatible e he f hf).contDiffOn (n := ∞)
      (e.symm.trans f).open_source.uniqueDiffOn).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ] using h

/-- Every specified neighborhood contains a genuine smooth coordinate disk
centered at the same original point, including its entire closed disk. -/
theorem RiemannSurface.exists_smoothDiskNeighborhood_subset
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (p : X) (W : Set X) (hW : W ∈ 𝓝 p) :
    ∃ d : SmoothDiskNeighborhood R, d.chart 0 = p ∧ d.closedDisk ⊆ W := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealSmoothManifold
  let e := chartAt ℂ p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have htarget : e p ∈ e.target := e.map_source hp
  have hnear : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e p) := by
    apply inter_mem (e.open_target.mem_nhds htarget)
    apply (e.continuousAt_symm htarget).preimage_mem_nhds
    rwa [e.left_inv hp]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let a : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (r : ℂ) hrC).trans (Homeomorph.addLeft (e p))
  have ha (z : ℂ) : a z = e p + (r : ℂ) * z := rfl
  have has (z : ℂ) : a.symm z = (r : ℂ)⁻¹ * (z - e p) := by
    change (r : ℂ)⁻¹ * (-e p + z) = _
    congr 1
    ring
  have haSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a := by
    rw [contMDiff_iff_contDiff]
    change ContDiff ℝ ∞ (fun z : ℂ => e p + (r : ℂ) * z)
    fun_prop
  have haInvSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a.symm := by
    rw [contMDiff_iff_contDiff]
    rw [show (a.symm : ℂ → ℂ) = (fun z => (r : ℂ)⁻¹ * (z - e p)) from funext has]
    fun_prop
  let χ := a.toOpenPartialHomeomorph.trans e.symm
  have hsmall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
      a z ∈ e.target ∩ e.symm ⁻¹' W := by
    apply hball
    rw [Metric.mem_ball, ha, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    calc
      r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr.le
      _ = r := mul_one _
      _ < ε := half_lt_self hε
  have hχsource : closedBall (0 : ℂ) 1 ⊆ χ.source := by
    intro z hz
    exact ⟨mem_univ _, (hsmall hz).1⟩
  let d : SmoothDiskNeighborhood R :=
    { chart := χ
      closedBall_subset_source := hχsource
      contMDiffOn_forward := by
        change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e.symm ∘ a) (univ ∩ a ⁻¹' e.target)
        exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).comp'
          haSmooth.contMDiffOn
      contMDiffOn_inverse := by
        change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a.symm ∘ e) (e.source ∩ e ⁻¹' univ)
        exact haInvSmooth.comp_contMDiffOn
          ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).mono inter_subset_left) }
  refine ⟨d, ?_, ?_⟩
  · change e.symm (a 0) = p
    rw [ha, mul_zero, add_zero, e.left_inv hp]
  · rintro x ⟨z, hz, rfl⟩
    exact (hsmall hz).2

/-- Finitely many actual specified points admit actual smooth coordinate
disks with these centers and pairwise disjoint closed disk images. -/
theorem RiemannSurface.exists_pairwise_disjoint_smoothDisks
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X) (P : Finset X) :
    ∃ d : P → SmoothDiskNeighborhood R,
      (∀ p : P, (d p).chart 0 = p.val) ∧
      Pairwise (fun p q : P => Disjoint (d p).closedDisk (d q).closedDisk) := by
  let := R.t2Space
  obtain ⟨W, hW, hdisj⟩ := P.finite_toSet.t2_separation
  have hex (p : P) := R.exists_smoothDiskNeighborhood_subset p.val (W p.val)
    ((hW p.val).2.mem_nhds (hW p.val).1)
  choose d hcenter hsub using hex
  refine ⟨d, hcenter, ?_⟩
  intro p q hpq
  exact (hdisj p.property q.property (fun h => hpq (Subtype.ext h))).mono (hsub p) (hsub q)

end LowDimensionalTopology.Geometry.Surfaces
