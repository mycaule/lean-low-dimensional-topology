module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.PencilSquare
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.LocalProjectiveConjugacy
public import Mathlib.Analysis.Real.Sqrt

public section
noncomputable section

open Set Filter
open scoped Topology MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private def positiveDetSL (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) : SL(2, ℝ) :=
  ⟨(Real.sqrt g.val.det)⁻¹ • g.val, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']⟩

private def nearIdentitySL (g : GL (Fin 2) ℝ) : SL(2, ℝ) :=
  if h : 0 < g.val.det then positiveDetSL g h else 1

private theorem nearIdentitySL_of_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) :
    nearIdentitySL g = positiveDetSL g hg := dite_eq_left hg

theorem LocalPSLProjectiveConjugacy.toGL {I : Set ℝ} {h : I → OnePoint ℝ}
    (hh : LocalPSLProjectiveConjugacy h) : LocalProjectiveConjugacy h := by
  have hdet : Continuous (fun g : GL (Fin 2) ℝ ↦ g.val.det) := Units.continuous_val.matrix_det
  have hpos : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, 0 < g.val.det :=
    hdet.continuousAt.eventually (Ioi_mem_nhds (by simp))
  have hn : Tendsto nearIdentitySL (𝓝 1) (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    have hc : ContinuousAt (fun g : GL (Fin 2) ℝ ↦ (Real.sqrt g.val.det)⁻¹ • g.val) 1 :=
      ((Real.continuous_sqrt.comp hdet).continuousAt.inv₀ (by simp)).smul
        Units.continuous_val.continuousAt
    have hlim : Tendsto (fun g : GL (Fin 2) ℝ ↦ (Real.sqrt g.val.det)⁻¹ • g.val)
        (𝓝 1) (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by simpa using hc.tendsto
    apply hlim.congr'
    filter_upwards [hpos] with g hg
    exact congrArg (fun k : SL(2, ℝ) ↦ (k : PencilMatrix ℝ)) (nearIdentitySL_of_pos g hg).symm
  have hq : Tendsto (fun g ↦ (nearIdentitySL g : PSL(2, ℝ))) (𝓝 1) (𝓝 1) :=
    (QuotientGroup.continuous_mk.tendsto 1).comp hn
  intro r hr hrI
  obtain ⟨l, u, hlu, hJ, hg⟩ := hh r hr hrI
  refine ⟨l, u, hlu, hJ, ?_⟩
  filter_upwards [hq.eventually hg, hpos] with g hret hgpos
  have he : Matrix.ProjGenLinGroup.mk g =
      Matrix.ProjectiveSpecialLinearGroup.toPGL (nearIdentitySL g : PSL(2, ℝ)) := by
    rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, nearIdentitySL_of_pos g hgpos]
    apply (pgl_eq_iff_unit_smul_matrix _ _).mpr
    exact ⟨Units.mk0 _ (inv_ne_zero (Real.sqrt_pos.mpr hgpos).ne'), rfl⟩
  simpa only [he] using hret

end LowDimensionalTopology.Geometry.GeodesicRigidity
