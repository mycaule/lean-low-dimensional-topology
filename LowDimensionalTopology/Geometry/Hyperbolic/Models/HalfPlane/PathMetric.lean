module
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricVariation
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicSegments

/-! The native hyperbolic distance is the infimum of genuine path variations.
An actual isometrically parametrized geodesic interval realizes the infimum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual native hyperbolic metric is realized by the variation of a true path. -/
theorem exists_halfPlane_path_variation_eq_edist (z w : ℍ) :
    ∃ Γ : Path z w, eVariationOn Γ univ = edist z w := by
  by_cases hzw : z = w
  · subst w
    refine ⟨Path.refl z, ?_⟩
    rw [edist_self]
    apply (eVariationOn.eq_zero_iff _).mpr
    intro _ _ _ _
    exact edist_self z
  · have hz : z ∈ closedHSegment z w :=
      mem_closedHSegment_of_dist_triangle_eq hzw (by rw [dist_self, zero_add])
    obtain ⟨γ, hγ, a, b, hab, ha, hb, -⟩ := hz
    let φ : I → ℝ := fun t => a + (b - a) * t.val
    have hφ : Continuous φ := by fun_prop
    have hφ₀ : φ 0 = a := by simp [φ]
    have hφ₁ : φ 1 = b := by dsimp [φ]; ring
    let L : Path z w := ⟨⟨γ ∘ φ, hγ.1.continuous.comp hφ⟩,
      by change γ (φ 0) = z; rw [hφ₀, ha],
      by change γ (φ 1) = w; rw [hφ₁, hb]⟩
    have hvar : eVariationOn L univ = eVariationOn φ univ :=
      Auxiliary.Topology.eVariationOn_eq_of_pair_edist_eq _ _ univ (fun u _ v _ => hγ.1.edist_eq _ _)
    have hmono : Monotone φ := by
      intro u v huv
      change a + (b - a) * u.val ≤ a + (b - a) * v.val
      have huvR : u.val ≤ v.val := huv
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huvR)]
    have hv := (hmono.monotoneOn univ).eVariationOn_eq (a := (0 : I)) (b := 1)
      (mem_univ _) (mem_univ _)
    have hI : Icc (0 : I) 1 = univ := eq_univ_iff_forall.mpr (fun _ => ⟨bot_le, le_top⟩)
    rw [hI, inter_univ, hφ₀, hφ₁] at hv
    have hdist : edist z w = ENNReal.ofReal (b - a) := by
      rw [edist_dist, ← ha, ← hb, hγ.1.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact ⟨L, hvar.trans (hv.trans hdist.symm)⟩

theorem halfPlane_edist_eq_iInf_path_variation (z w : ℍ) :
    edist z w = ⨅ Γ : Path z w, eVariationOn Γ univ := by
  apply le_antisymm
  · apply le_iInf
    intro Γ
    simpa only [Γ.source, Γ.target] using eVariationOn.edist_le Γ (mem_univ (0 : I)) (mem_univ (1 : I))
  · obtain ⟨Γ, hΓ⟩ := exists_halfPlane_path_variation_eq_edist z w
    exact (iInf_le _ Γ).trans hΓ.le

end LowDimensionalTopology.Geometry.Hyperbolic
