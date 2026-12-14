module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.LocalProjectiveConjugacy
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.StandardScalars
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.CharacterDefects
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.CircleCayley
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.MultiplicativeGraphStabilizer

public section
noncomputable section

open Set Filter
open scoped MatrixGroups Topology OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private theorem exclude_character_conjugacy {I : Set ℝ} (k : I → OnePoint ℝ) (η : I → ℂˣ)
    (C : PGL(2, ℂ)) (hC : ∀ t : I, C • OnePoint.map Complex.ofRealHom (k t) =
      ((η t : ℂ) : OnePoint ℂ)) {r : ℝ} (hr : 0 < r) (hKI : Ioo (-r) r ⊆ I)
    (H : AddChar ℝ ℂˣ) (hH : ∀ l u : ℝ, l < u → ¬ (H '' Ioo l u).Countable)
    {D : Set ℂˣ} (hD : D.Countable)
    (hη : ∀ t : I, (t : ℝ) ∈ Ioo (-r) r → ∃ d ∈ D, η t = H t * d) :
    ¬ LocalProjectiveConjugacy k := by
  intro hloc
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
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hs
  let a := 1 + d / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have ham : a ∈ Metric.ball 1 d := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ha)]
    dsimp [a]
    linarith
  obtain ⟨M, hM⟩ := hball ham
  have hto : MapsTo (a * ·) (Ioo l u) (Ioo (-r) r) := fun x hx ↦ (hM x hx).choose
  let F (n : ℕ) := C * Matrix.ProjGenLinGroup.map Complex.ofRealHom (M n) * C⁻¹
  apply not_mobius_cover_of_countable_character_error H hH hKI η hD hη ha.ne'
    (by linarith : a ≠ -1) isOpen_Ioo (Set.nonempty_Ioo.mpr hlu)
    (Ioo_subset_Icc_self.trans hJ) hto F
  intro x hx
  obtain ⟨hy, n, hn⟩ := hM x hx
  refine ⟨n, ?_⟩
  let xI : I := ⟨x, hKI (hJ (Ioo_subset_Icc_self hx))⟩
  let yI : I := ⟨a * x, hKI hy⟩
  have hxy : M n • k xI = k yI := hn
  change (C * Matrix.ProjGenLinGroup.map Complex.ofRealHom (M n) * C⁻¹) •
    ((η xI : ℂ) : OnePoint ℂ) = ((η yI : ℂ) : OnePoint ℂ)
  rw [← hC xI, ← hC yI, mul_smul, inv_smul_smul, mul_smul, ← complexify_pgl_smul, hxy]

theorem split_multiplicative_defects_excluded {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) (η : I → ℝˣ)
    (hfib : ∀ z, (η ⁻¹' {z}).Countable) (hdef : (localMultiplicativeDefects η).Countable) :
    ¬ LocalProjectiveConjugacy (fun t ↦ ((η t : ℝ) : OnePoint ℝ)) := by
  obtain ⟨r, hr, hKI, H, hH, D, hD, hη⟩ :=
    split_character_of_countable_multiplicative_defects hI η hfib hdef
  exact exclude_character_conjugacy _ _ 1 (fun t ↦ by simp) hr hKI H hH hD hη

theorem circle_multiplicative_defects_excluded {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) (η : I → Circle)
    (hfib : ∀ z, (η ⁻¹' {z}).Countable) (hdef : (localMultiplicativeDefects η).Countable) :
    ¬ LocalProjectiveConjugacy (fun t ↦ circleCayleyEquiv.symm (η t)) := by
  obtain ⟨r, hr, hKI, H, hH, D, hD, hη⟩ :=
    circle_character_of_countable_multiplicative_defects hI η hfib hdef
  apply exclude_character_conjugacy _ _ circleCayleyProjectivity _ hr hKI H hH hD hη
  intro t
  rw [circleCayley_action]
  exact congrArg (fun c : Circle ↦ ((c : ℂ) : OnePoint ℂ)) (circleCayleyEquiv.apply_symm_apply _)

end LowDimensionalTopology.Geometry.GeodesicRigidity
