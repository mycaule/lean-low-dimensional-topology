module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalInversionCover

@[expose] public section
noncomputable section

open Set Filter
open scoped MatrixGroups Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

theorem analytic_inversion_cover (B : ℝ →+ ℝ) {J : Set ℝ}
    (hJ : IsOpen J) (hne : J.Nonempty)
    (hconj : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ x ∈ J, ∀ y : ℝ, g • (x : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ i, M i • (B x : OnePoint ℝ) = (B y : OnePoint ℝ)) :
    AnalyticGraphCover (fun x : {x : ℝ // x ≠ 0} ↦ B x) (fun x ↦ B (x : ℝ)⁻¹) := by
  obtain ⟨C, hC, hcov⟩ := projective_inversion_cover B hJ hne hconj
  let : Countable C := hC.to_subtype
  exact AnalyticGraphCover.of_projective (fun c : C ↦ c.1) fun x ↦ by
    obtain ⟨c, hc, he⟩ := hcov x x.2
    exact ⟨⟨c, hc⟩, he⟩

/-- Hua's identity transports the analytic cover of inversion to a cover of the square. -/
theorem analytic_square_cover (B : ℝ →+ ℝ)
    (hinv : AnalyticGraphCover (fun x : {x : ℝ // x ≠ 0} ↦ B x)
      (fun x ↦ B (x : ℝ)⁻¹)) :
    AnalyticGraphCover B (fun x : ℝ ↦ B (x ^ 2)) := by
  apply AnalyticGraphCover.of_countable_exception (E := ({0, -1} : Set ℝ)) (by simp)
  let D := {x : ℝ // x ∉ ({0, -1} : Set ℝ)}
  have hgood (x : D) : (x : ℝ) ≠ 0 ∧ (x : ℝ) + 1 ≠ 0 := by
    have hh := x.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hh
    exact ⟨hh.1, fun he ↦ hh.2 (by linarith only [he])⟩
  let p (x : D) := B x
  have hfirst : AnalyticGraphCover p (fun x : D ↦ B (x : ℝ)⁻¹) :=
    hinv.reindex fun x : D ↦ ⟨x, (hgood x).1⟩
  have hnext : AnalyticGraphCover (fun x : D ↦ B ((x : ℝ) + 1))
      (fun x ↦ B ((x : ℝ) + 1)⁻¹) :=
    hinv.reindex fun x : D ↦ ⟨(x : ℝ) + 1, (hgood x).2⟩
  have hshift : AnalyticGraphCover p (fun x : D ↦ B ((x : ℝ) + 1)) :=
    ((AnalyticGraphCover.id p).add_const (B 1)).congr fun x ↦ (map_add B _ _).symm
  have hdiff : AnalyticGraphCover p (fun x : D ↦ B ((x : ℝ)⁻¹ - ((x : ℝ) + 1)⁻¹)) :=
    (hfirst.sub (hshift.trans hnext)).congr fun x ↦ (map_sub B _ _).symm
  have hidentity (x : D) : (x : ℝ)⁻¹ - ((x : ℝ) + 1)⁻¹ =
      ((x : ℝ) * ((x : ℝ) + 1))⁻¹ := by
    have hh := hgood x
    field_simp [hh.1, hh.2]
    ring
  have hnonzero (x : D) : (x : ℝ)⁻¹ - ((x : ℝ) + 1)⁻¹ ≠ 0 :=
    (hidentity x).trans_ne (inv_ne_zero (mul_ne_zero (hgood x).1 (hgood x).2))
  have hlast := hinv.reindex fun x : D ↦
    (⟨(x : ℝ)⁻¹ - ((x : ℝ) + 1)⁻¹, hnonzero x⟩ : {x : ℝ // x ≠ 0})
  apply ((hdiff.trans hlast).sub (AnalyticGraphCover.id p)).congr
  intro x
  change B (((x : ℝ)⁻¹ - ((x : ℝ) + 1)⁻¹)⁻¹) - B (x : ℝ) = B ((x : ℝ) ^ 2)
  rw [← map_sub, hidentity, inv_inv]
  congr 1
  ring

theorem analytic_polarization_cover (B : ℝ →+ ℝ)
    (hsquare : AnalyticGraphCover B (fun x : ℝ ↦ B (x ^ 2))) (a : ℝ) :
    AnalyticGraphCover B (fun x : ℝ ↦ B (a * x)) := by
  have hshift : AnalyticGraphCover B (fun x : ℝ ↦ B (x + a)) :=
    ((AnalyticGraphCover.id B).add_const (B a)).congr fun x ↦ (map_add B _ _).symm
  have hs := hsquare.reindex (fun x : ℝ ↦ x + a)
  have hh := (((hshift.trans hs).sub hsquare).add_const (-B (a ^ 2))).const_mul (1 / 2 : ℝ)
  apply hh.congr
  intro x
  change 1 / 2 * (B ((x + a) ^ 2) - B (x ^ 2) + -B (a ^ 2)) = B (a * x)
  have hpoly : (x + a) ^ 2 = x ^ 2 + a ^ 2 + (a * x + a * x) := by ring
  rw [hpoly, map_add, map_add, map_add]
  ring

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
