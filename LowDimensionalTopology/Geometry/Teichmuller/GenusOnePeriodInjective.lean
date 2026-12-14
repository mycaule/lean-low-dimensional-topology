module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOneModularMarking

/-!
# Injectivity of the actual original marked-torus period family

The quotient relation supplies a biholomorphic target change and a genuine
marking homotopy. Its affine lift has the same two original period displacements
as the other marking. The first displacement fixes the affine multiplier, and
the second determines the upper-half-plane parameter.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- Distinct periods give distinct points of the original smooth-marked quotient.
The source and target are the original normalized tori and actual markings. -/
theorem normalizedFamilyPoint_injective (τ₀ : ℍ) :
    Function.Injective (normalizedFamilyPoint τ₀) := by
  intro τ σ h
  change TeichmullerSpace.mk (normalizedMarkedFamily τ₀ τ) =
    TeichmullerSpace.mk (normalizedMarkedFamily τ₀ σ) at h
  obtain ⟨e, he, hhom⟩ :=
    (TeichmullerSpace.mk_eq_mk_iff (normalizedMarkedFamily τ₀ τ)
      (normalizedMarkedFamily τ₀ σ)).mp h
  let T₀ := normalizedTorusModel τ₀
  let T := normalizedTorusModel τ
  let U := normalizedTorusModel σ
  obtain ⟨a, d, _ha, hcover⟩ := T.analytic_homeomorph_has_affine_lift U e he
  let f : C(ComplexTorusCarrier, ComplexTorusCarrier) :=
    ⟨fun x => e ((periodMarking τ₀ τ).toHomeomorph x),
      e.continuous.comp (periodMarking τ₀ τ).toHomeomorph.continuous⟩
  let g : C(ComplexTorusCarrier, ComplexTorusCarrier) :=
    ⟨(periodMarking τ₀ σ).toHomeomorph,
      (periodMarking τ₀ σ).toHomeomorph.continuous⟩
  change ContinuousMap.Homotopic f g at hhom
  let F : C(ℂ, ℂ) :=
    ⟨fun z => a * periodChange τ₀ τ z + d, by fun_prop⟩
  let G : C(ℂ, ℂ) :=
    ⟨periodChange τ₀ σ, (periodChange τ₀ σ).continuous⟩
  have hF : U.projection ∘ F = f ∘ T₀.projection := by
    funext z
    change U.projection (a * periodChange τ₀ τ z + d) =
      e ((periodMarking τ₀ τ).toHomeomorph (T₀.projection z))
    rw [(periodMarking_spec τ₀ τ).2]
    exact (hcover (periodChange τ₀ τ z)).symm
  have hG : U.projection ∘ G = g ∘ T₀.projection := by
    funext z
    exact ((periodMarking_spec τ₀ σ).2 z).symm
  obtain ⟨C, hC⟩ := (T₀.homotopic_iff_transported_basis_loops U f g).mp hhom
  have hdispl (i : Fin 2) :
      F (normalizedTorusBasis τ₀ i) - F 0 =
        G (normalizedTorusBasis τ₀ i) - G 0 :=
    T₀.lift_displacement_eq_of_transported_loop U f g F G hF hG
      (normalizedTorusBasis τ₀ i) (Submodule.subset_span (Set.mem_range_self i)) C (hC i)
  have ha : a = 1 := by
    have hb : a * normalizedTorusBasis τ 0 = normalizedTorusBasis σ 0 := by
      simpa only [F, G, ContinuousMap.coe_mk, periodChange_basis, map_zero,
        mul_zero, zero_add, add_sub_cancel_right, sub_zero] using hdispl 0
    simpa only [normalizedTorusBasis_zero, mul_one] using hb
  apply UpperHalfPlane.ext
  have hb : normalizedTorusBasis τ 1 = normalizedTorusBasis σ 1 := by
    simpa only [F, G, ContinuousMap.coe_mk, periodChange_basis, map_zero,
      mul_zero, zero_add, ha, one_mul, add_sub_cancel_right, sub_zero] using hdispl 1
  simpa only [normalizedTorusBasis_one] using hb

/-- Equality in the existing original quotient is precisely equality of the
upper-half-plane parameter for this actual family. -/
theorem normalizedFamilyPoint_eq_iff (τ₀ τ σ : ℍ) :
    normalizedFamilyPoint τ₀ τ = normalizedFamilyPoint τ₀ σ ↔ τ = σ :=
  (normalizedFamilyPoint_injective τ₀).eq_iff

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
