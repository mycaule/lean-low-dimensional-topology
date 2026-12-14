module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalInversionRigidity

public section
noncomputable section

open Set Filter
open scoped MatrixGroups Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

/-- `prop:additive-rigidity`: the new analytic inversion route for countable additive defects. -/
theorem local_countable_additive_defect_rigidity {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ))
    (h : I → ℝ) (hfib : ∀ y, (h ⁻¹' {y}).Countable) (hdef : (localAdditiveDefects h).Countable)
    (hconj : LocalProjectiveConjugacy (fun t ↦ (h t : OnePoint ℝ))) :
    ∃ r > 0, Ioo (-r) r ⊆ I ∧ ∃ c : ℝ, c ≠ 0 ∧ ∃ D : Set ℝ, D.Countable ∧
      ∀ t : I, (t : ℝ) ∈ Ioo (-r) r → h t - c * t ∈ D := by
  obtain ⟨r, hr, hKI, B, hB, W, hW, herr⟩ := countable_defect_additive_injection hI h hfib hdef
  let K := Ioo (-r) r
  let S := (fun d : ℝ ↦ affineProjectivity 1 (-d) one_ne_zero) '' W
  have hS : S.Countable := hW.image _
  have hcharts (t : K) : ∃ P ∈ S, (B t : OnePoint ℝ) = P • (h ⟨t, hKI t.2⟩ : OnePoint ℝ) := by
    let d := h ⟨t, hKI t.2⟩ - B t
    refine ⟨affineProjectivity 1 (-d) one_ne_zero, ⟨d, herr _ t.2, rfl⟩, ?_⟩
    rw [affineProjectivity_apply, OnePoint.coe_eq_coe]
    dsimp only [d]
    ring
  have hloc := (hconj.restrict hKI).of_countable_coordinates hS hcharts
  obtain ⟨l, u, hlu, hJ, hg⟩ := hloc r hr Subset.rfl
  have hglobal : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ x ∈ Ioo l u, ∀ y : ℝ, g • (x : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ i, M i • (B x : OnePoint ℝ) = (B y : OnePoint ℝ) := by
    filter_upwards [hg] with g hret
    obtain ⟨M, hM⟩ := hret
    refine ⟨M, fun x hx y hy ↦ ?_⟩
    obtain ⟨z, hz, i, hi⟩ := hM x hx
    have hz' : g • (x : OnePoint ℝ) = (z.val : OnePoint ℝ) := by
      simpa only [OnePoint.pglMk_smul] using hz
    have hzy : (z : ℝ) = y := OnePoint.coe_injective (hz'.symm.trans hy)
    exact ⟨i, by simpa only [← hzy] using hi⟩
  obtain ⟨c, hc, E, hE, he⟩ := uniform_additive_error_of_local_projective_conjugacy
    B hB isOpen_Ioo (Set.nonempty_Ioo.mpr hlu) hglobal
  refine ⟨r, hr, hKI, c, hc, image2 (· + ·) W (range E), hW.image2 hE _, fun t ht ↦ ?_⟩
  refine ⟨h t - B t, herr t ht, E t, mem_range_self (t : ℝ), ?_⟩
  rw [he]
  ring

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
