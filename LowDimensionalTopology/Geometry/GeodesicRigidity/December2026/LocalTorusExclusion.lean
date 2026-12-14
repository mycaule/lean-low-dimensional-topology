module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.LocalProjectiveConjugacy
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.StandardScalars
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalTorusPowers
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalTorusPolynomial
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Excluding the two tori by the dilation (n+1)/n -/

@[expose] public section
noncomputable section

open Function Set Filter
open scoped Topology MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

private theorem exclude_torus {G : Type*} [CommGroup G] {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ))
    (η : I → G) (hfib : ∀ z, (η ⁻¹' {z}).Countable) (hdef : (localMultiplicativeDefects η).Countable)
    (φ : G →* ℂˣ) (hi : Injective φ)
    (k : I → OnePoint ℝ) (C : PGL(2, ℂ))
    (hC : ∀ t, C • OnePoint.map Complex.ofRealHom (k t) = ((φ (η t) : ℂ) : OnePoint ℂ)) :
    ¬ LocalProjectiveConjugacy k := by
  intro hloc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hI
  have hKI : Ioo (-r) r ⊆ I := by simpa only [Real.ball_eq_Ioo, zero_add, zero_sub] using hball
  obtain ⟨l, u, hlu, hJ, hnear⟩ := hloc r hr hKI
  have hmap : Filter.map (Units.val : ℝˣ → ℝ) (𝓝 (1 : ℝˣ)) = 𝓝 (1 : ℝ) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).map_nhds_eq (1 : ℝˣ)
  have hone : scalingGL 1 = 1 := Units.ext Matrix.one_fin_two.symm
  have hs : ∀ᶠ a : ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ), ∀ (x : ℝ) (hx : x ∈ Ioo l u),
      ∃ hy : a * x ∈ Ioo (-r) r, ∃ n,
        M n • k ⟨x, hKI (hJ (Ioo_subset_Icc_self hx))⟩ = k ⟨a * x, hKI hy⟩ := by
    rw [← hmap, Filter.eventually_map]
    filter_upwards [(continuous_scalingGL.tendsto' 1 1 hone).eventually hnear] with a ha
    obtain ⟨M, hM⟩ := ha
    refine ⟨M, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, n, hn⟩ := hM x hx
    have hscale : Matrix.ProjGenLinGroup.mk (scalingGL a) • (x : OnePoint ℝ) =
        (((a : ℝ) * x : ℝ) : OnePoint ℝ) := by
      rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
      simp [scalingGL]
    have he : (a : ℝ) * x = (y : ℝ) := OnePoint.coe_injective (hscale.symm.trans hy)
    exact ⟨he.symm ▸ y.2, n, by simpa only [he] using hn⟩
  have ht : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨n, hn, M, hM⟩ := ((eventually_gt_atTop 0).and (ht.eventually hs)).exists
  let F (i : ℕ) := C * Matrix.ProjGenLinGroup.map Complex.ofRealHom (M i) * C⁻¹
  let D := Subgroup.closure (localMultiplicativeDefects η)
  let Z (i : ℕ) (d : G) := {z : ℂ | ∃ w : ℂ,
    F i • (z : OnePoint ℂ) = (w : OnePoint ℂ) ∧ w ^ n = (φ d : ℂ) * z ^ (n + 1)}
  have hz (i : ℕ) (d : G) : (Z i d).Countable :=
    (torus_finite_solutions (F i) n (φ d).ne_zero).countable
  let W := ⋃ i : ℕ, ⋃ d ∈ (D : Set G), Z i d
  have hw : W.Countable :=
    countable_iUnion fun i => (countable_defect_group η hdef).biUnion (fun d _ => hz i d)
  let E := (fun d => (φ d : ℂ)) ⁻¹' W
  have hE : E.Countable := hw.preimage (Units.val_injective.comp hi)
  have hc := (hE.biUnion (fun d _ => hfib d)).image (Subtype.val : I → ℝ)
  obtain ⟨x, hx, hnot⟩ := (hc.dense_compl ℝ).inter_open_nonempty (Ioo l u)
    isOpen_Ioo (Set.nonempty_Ioo.mpr hlu)
  obtain ⟨hy, i, hn'⟩ := hM x hx
  let a : I := ⟨x, hKI (hJ (Ioo_subset_Icc_self hx))⟩
  let b : I := ⟨(1 + 1 / (n : ℝ)) * x, hKI hy⟩
  let d := η b ^ n / η a ^ (n + 1)
  have hd : d ∈ D := consecutive_powers η hKI hn a b hy rfl
  apply hnot
  refine ⟨a, mem_iUnion₂.mpr ⟨η a, ?_, rfl⟩, rfl⟩
  change (φ (η a) : ℂ) ∈ W
  refine mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨d, hd, (φ (η b) : ℂ), ?_, ?_⟩⟩
  · have hab : M i • k a = k b := hn'
    dsimp only [F]
    rw [← hC, ← hC, mul_smul, inv_smul_smul, mul_smul,
      ← complexify_pgl_smul, hab]
  · have he : φ (η b) ^ n = φ d * φ (η a) ^ (n+1) := by
      dsimp only [d]
      rw [map_div, map_pow, map_pow, div_mul_cancel]
    exact_mod_cast congrArg (Units.val : ℂˣ → ℂ) he

theorem exclude_split {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) (η : I → ℝˣ)
    (hfib : ∀ z, (η ⁻¹' {z}).Countable) (hdef : (localMultiplicativeDefects η).Countable) :
    ¬ LocalProjectiveConjugacy (fun t ↦ ((η t : ℝ) : OnePoint ℝ)) := by
  apply exclude_torus hI η hfib hdef (Units.map Complex.ofRealHom.toMonoidHom) _ _ 1
  · intro t
    simp
  · intro x y h
    exact Units.ext (Complex.ofReal_injective (congrArg Units.val h))

theorem exclude_circle {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) (η : I → Circle)
    (hfib : ∀ z, (η ⁻¹' {z}).Countable) (hdef : (localMultiplicativeDefects η).Countable) :
    ¬ LocalProjectiveConjugacy (fun t ↦ circleCayleyEquiv.symm (η t)) := by
  apply exclude_torus hI η hfib hdef Circle.toUnits _ _ circleCayleyProjectivity
  · intro t
    rw [circleCayley_action]
    exact congrArg (fun c : Circle ↦ ((c : ℂ) : OnePoint ℂ)) (circleCayleyEquiv.apply_symm_apply _)
  · exact fun _ _ hh ↦ Circle.ext (congrArg (Units.val : ℂˣ → ℂ) hh)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
