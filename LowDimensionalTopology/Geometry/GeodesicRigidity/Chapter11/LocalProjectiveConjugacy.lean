module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveLineAgreement
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.AdditiveInjection
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient

public section
noncomputable section

open Set Filter
open scoped MatrixGroups Topology OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

@[expose]
def LocalProjectiveConjugacyFor {G : Type*} [TopologicalSpace G] [One G] (π : G → PGL(2, ℝ))
    {I : Set ℝ} (h : I → OnePoint ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ hrI : Ioo (-r) r ⊆ I,
    ∃ (l u : ℝ), l < u ∧ ∃ hJ : Icc l u ⊆ Ioo (-r) r,
      ∀ᶠ g : G in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ), ∀ (x : ℝ) (hx : x ∈ Ioo l u),
        ∃ y : Ioo (-r) r, π g • (x : OnePoint ℝ) = (y.val : OnePoint ℝ) ∧
          ∃ n, M n • h ⟨x, hrI (hJ (Ioo_subset_Icc_self hx))⟩ = h ⟨y, hrI y.property⟩

abbrev LocalProjectiveConjugacy {I : Set ℝ} (h : I → OnePoint ℝ) :=
  LocalProjectiveConjugacyFor (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := ℝ)) h

abbrev LocalPSLProjectiveConjugacy {I : Set ℝ} (h : I → OnePoint ℝ) :=
  LocalProjectiveConjugacyFor (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)) h

theorem countable_family_in_sequence {α ι : Type*} [Inhabited α] [Countable ι] (F : ι → α) :
    ∃ N : ℕ → α, ∀ i, ∃ n, N n = F i := by
  obtain ⟨N, hN⟩ := ((Set.countable_range F).insert default).exists_eq_range
    ⟨default, mem_insert _ _⟩
  refine ⟨N, fun i ↦ ?_⟩
  change F i ∈ range N
  rw [← hN]
  exact mem_insert_of_mem _ (mem_range_self (f := F) i)

theorem LocalProjectiveConjugacyFor.restrict {G : Type*} [TopologicalSpace G] [One G]
    {π : G → PGL(2, ℝ)} {I K : Set ℝ} {h : I → OnePoint ℝ}
    (hh : LocalProjectiveConjugacyFor π h) (hKI : K ⊆ I) :
    LocalProjectiveConjugacyFor π (fun x : K ↦ h ⟨x, hKI x.2⟩) :=
  fun r hr hrK ↦ hh r hr (hrK.trans hKI)

theorem LocalProjectiveConjugacyFor.of_countable_coordinates
    {G : Type*} [TopologicalSpace G] [One G] {π : G → PGL(2, ℝ)} {I : Set ℝ} {h k : I → OnePoint ℝ}
    (hh : LocalProjectiveConjugacyFor π h) {S : Set (PGL(2, ℝ))} (hS : S.Countable)
    (hcharts : ∀ t : I, ∃ P ∈ S, k t = P • h t) : LocalProjectiveConjugacyFor π k := by
  let : Countable S := hS.to_subtype
  let : Inhabited (PGL(2, ℝ)) := ⟨1⟩
  intro r hr hrI
  obtain ⟨l, u, hlu, hJ, hnear⟩ := hh r hr hrI
  refine ⟨l, u, hlu, hJ, ?_⟩
  filter_upwards [hnear] with g hg
  obtain ⟨M, hM⟩ := hg
  let F (e : S × ℕ × S) := e.1.val * M e.2.1 * e.2.2.val⁻¹
  obtain ⟨N, hN⟩ := countable_family_in_sequence F
  refine ⟨N, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, i, hi⟩ := hM x hx
  obtain ⟨P, hP, he⟩ := hcharts ⟨x, hrI (hJ (Ioo_subset_Icc_self hx))⟩
  obtain ⟨Q, hQ, hy'⟩ := hcharts ⟨y, hrI y.2⟩
  obtain ⟨n, hn⟩ := hN (⟨Q, hQ⟩, i, ⟨P, hP⟩)
  refine ⟨y, hy, n, ?_⟩
  simp only [hn, F, he, hy', mul_smul, inv_smul_smul, hi]

end LowDimensionalTopology.Geometry.GeodesicRigidity
