module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticInverse

@[expose] public section
noncomputable section

open Set Filter
open scoped MatrixGroups Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

/-- `thm:inversion-rigidity`, using the two additive-analytic arguments in the new proof. -/
theorem inversion_analytic_rigidity (B : ℝ →+ ℝ) (hB : Function.Injective B)
    (hinv : AnalyticGraphCover (fun x : {x : ℝ // x ≠ 0} ↦ B x)
      (fun x ↦ B (x : ℝ)⁻¹)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ E : ℝ →+ ℝ, (range E).Countable ∧
      ∀ x : ℝ, B x = c * x + E x := by
  have hsquare := analytic_square_cover B hinv
  have hsl (a : ℝ) : ∃! c : ℝ,
      (range ((B.comp (AddMonoidHom.mulLeft a)) - (AddMonoidHom.mulLeft c).comp B)).Countable :=
    unique_slope_of_analytic_cover B (B.comp (AddMonoidHom.mulLeft a)) hB
      (analytic_polarization_cover B hsquare a)
  have hscalar := analytic_scalar_standard B hsl
  have hback := analytic_inverse_cover B hB hsquare hscalar
  obtain ⟨p, hp, _⟩ := unique_slope_of_analytic_cover B (AddMonoidHom.id ℝ) hB hback
  have hp₀ : p ≠ 0 := by
    intro he
    have hid : (AddMonoidHom.id ℝ - (AddMonoidHom.mulLeft p).comp B) = AddMonoidHom.id ℝ := by
      ext x
      change x - p * B x = x
      rw [he, zero_mul, sub_zero]
    rw [hid] at hp
    exact Set.not_countable_univ (by simpa only [AddMonoidHom.coe_id, range_id] using hp)
  let E := B - AddMonoidHom.mulLeft p⁻¹
  have hE : (range E).Countable := by
    apply (hp.image (fun z : ℝ ↦ -p⁻¹ * z)).mono
    rintro _ ⟨x, rfl⟩
    refine ⟨(AddMonoidHom.id ℝ - (AddMonoidHom.mulLeft p).comp B) x, mem_range_self _, ?_⟩
    change -p⁻¹ * (x - p * B x) = B x - p⁻¹ * x
    field_simp [hp₀]
    ring
  refine ⟨p⁻¹, inv_ne_zero hp₀, E, hE, fun x ↦ ?_⟩
  change B x = p⁻¹ * x + (B x - p⁻¹ * x)
  ring

/-- The scalar in the inversion theorem is unique, including among
decompositions with different additive error maps. -/
theorem inversion_scalar_unique (B : ℝ →+ ℝ) (hB : Function.Injective B)
    (hinv : AnalyticGraphCover (fun x : {x : ℝ // x ≠ 0} ↦ B x)
      (fun x ↦ B (x : ℝ)⁻¹)) :
    ∃! c : ℝ, c ≠ 0 ∧ ∃ E : ℝ →+ ℝ, (range E).Countable ∧
      ∀ x : ℝ, B x = c * x + E x := by
  obtain ⟨c, hc, E, hE, he⟩ := inversion_analytic_rigidity B hB hinv
  refine ⟨c, ⟨hc, E, hE, he⟩, ?_⟩
  rintro b ⟨_, F, hF, hf⟩
  apply unique_analytic_additive_slope (U := univ) Set.not_countable_univ (f := B)
  · apply hF.mono
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, by change F x = B x - b * x; rw [hf]; ring⟩
  · apply hE.mono
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, by change E x = B x - c * x; rw [he]; ring⟩

theorem uniform_additive_error_of_local_projective_conjugacy (B : ℝ →+ ℝ)
    (hB : Function.Injective B) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (hconj : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ x ∈ J, ∀ y : ℝ, g • (x : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ n, M n • (B x : OnePoint ℝ) = (B y : OnePoint ℝ)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ E : ℝ →+ ℝ, (range E).Countable ∧
      ∀ x : ℝ, B x = c * x + E x :=
  (inversion_scalar_unique B hB (analytic_inversion_cover B hJ hne hconj)).exists

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
