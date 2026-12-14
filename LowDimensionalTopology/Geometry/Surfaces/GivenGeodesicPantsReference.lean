module

public import LowDimensionalTopology.Geometry.Teichmuller.ClosedDecomposingSystemCardinalities
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNInitialIncidence

/-! A prescribed indexed geodesic pants system supplies complete genuine
original FN reference data. The input labels and all actual cuff traces
are retained, including when two cuffs border the same pants component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

set_option backward.isDefEq.respectTransparency false in
/-- No reference, intrinsic pants, boundary incidence, seam data, or pants
recognition assumption is supplied for the prescribed original system. -/
theorem exists_original_fn_reference_with_given_geodesic_circles
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (hinj : Function.Injective (fun j => range (L j).val))
    (hsys : IsGeodesicDecomposingSystem M (range (fun j => range (L j).val))) :
    ∃ (inc : OriginalFNCuffIncidence g) (D₀ : OriginalFNRealization M inc),
      ∀ j, range (D₀.cuff j).curve = range (L j).val := by
  classical
  choose q hq htrace using fun j => hsys.exists_geodesic (mem_range_self j)
  have hqinj : Function.Injective (fun j => range (q j).curve) := by
    intro i j hij
    apply hinj
    simpa only [htrace] using hij
  have hqsys : IsGeodesicDecomposingSystem M (range (fun j => range (q j).curve)) := by
    simpa only [htrace] using hsys
  have hpants (P : Set X)
      (hP : P ∈ geodesicComplementComponents (range (fun j => range (q j).curve))) :
      IsHyperbolicPairOfPants M P :=
    hqsys.isHyperbolicPairOfPants_of_mem R hg hR P hP
  obtain ⟨_hfin, hcfin, _hcard, hccard⟩ :=
    original_closed_geodesicCut_cardinalities_of_pants R hg hR hqsys.1 hpants
  let : Fintype {P : Set X // P ∈ geodesicComplementComponents
      (range (fun j => range (q j).curve))} := hcfin.fintype
  let component : Fin (2 * g - 2) ≃
      {P : Set X // P ∈ geodesicComplementComponents (range (fun j => range (q j).curve))} :=
    (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hccard)).symm
  obtain ⟨inc, D₀, hD₀, _hcomponent⟩ := exists_original_fn_realization_of_actual_pants M q hq hqinj
    hqsys component hpants
  exact ⟨inc, D₀, fun j => by rw [hD₀]; exact htrace j⟩

end LowDimensionalTopology.Geometry.Teichmuller
