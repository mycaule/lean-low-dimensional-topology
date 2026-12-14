module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAbelianCyclicNormalForm
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.GeneralizedModelSides
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HorocyclicRegions

/-! Finite original area excludes an abelian hyperbolic surface group when
a nonempty open region has frontier covered by genuine closed geodesics.
No compactness condition on its closure or frontier is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem exists_vertical_side_subset_of_frontier_subset_axis
    (V : Set ℍ) (hVo : IsOpen V) (hVn : V.Nonempty)
    (hfront : frontier V ⊆ {z : ℍ | z.re = 0}) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ {z : ℍ | 0 < ε * z.re} ⊆ V := by
  have hoff : ∃ z ∈ V, z.re ≠ 0 := by
    by_contra hn
    push Not at hn
    have he : UpperHalfPlane.re '' V = ({0} : Set ℝ) := by
      ext a
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hn z hz
      · intro ha
        obtain ⟨z, hz⟩ := hVn
        exact ⟨z, hz, (hn z hz).trans (mem_singleton_iff.mp ha).symm⟩
    exact not_isOpen_singleton (0 : ℝ) (he ▸ UpperHalfPlane.isOpenMap_re V hVo)
  obtain ⟨z, hzV, hz0⟩ := hoff
  obtain ⟨ε, hε, hzε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * z.re := by
    rcases lt_or_gt_of_ne hz0 with hz | hz
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hz⟩
  let S : Set ℍ := {w | 0 < ε * w.re}
  have hSc : IsPreconnected S := by
    rcases hε with rfl | rfl
    · simpa only [S, one_mul] using halfPlaneVerticalRight_isPreconnected 0
    · simpa only [S, hReCutLt, neg_one_mul, neg_pos] using hReCutLt_isPreconnected 0
  have hSf : Disjoint S (frontier V) := by
    apply disjoint_left.mpr
    intro w hw hf
    have he := hfront hf
    have hp : 0 < ε * w.re := hw
    rw [he, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hcover : S ⊆ V ∪ (closure V)ᶜ := by
    intro w hw
    by_cases hwV : w ∈ V
    · exact Or.inl hwV
    · right
      intro hwcl
      exact disjoint_left.mp hSf hw (hVo.frontier_eq ▸ ⟨hwcl, hwV⟩)
  refine ⟨ε, hε, ?_⟩
  rcases hSc.subset_or_subset hVo isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcover with h | h
  · exact h
  · exact False.elim (h hzε (subset_closure hzV))

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups DiscreteGroups.Action

set_option backward.isDefEq.respectTransparency false in
theorem HyperbolicSurfaceModel.not_abelian_of_finite_area_geodesic_frontier
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (K : Set X) (hK : IsOpen K) (hne : K.Nonempty)
    (harea : M.areaMeasure K < ⊤) (q : OriginalClosedGeodesic M)
    (hfront : ∀ x ∈ frontier K, ∃ r : OriginalClosedGeodesic M, x ∈ range r.curve) :
    ¬ ∀ f g : M.group, Commute f g := by
  intro hcomm
  obtain ⟨Q, L, hQ, hL, hgroup, hgeo⟩ := M.exists_cyclic_normal_form_of_abelian q hcomm
  let E := geometricHalfPlaneChart (originalHyperbolicDiscGroup M).asFuchsianDisc Q hQ
  let p : ℍ → X := fun w => M.discCover (E.symm w)
  have hpc : Continuous p := M.discCover_covering.continuous.comp E.symm.continuous
  let V := p ⁻¹' K
  have hVo : IsOpen V := hK.preimage hpc
  have hVn : V.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, hz⟩ := M.discCover_surjective x
    refine ⟨E z, ?_⟩
    change M.discCover (E.symm (E z)) ∈ K
    rwa [E.symm_apply_apply, hz]
  have hVfront : frontier V ⊆ {z : ℍ | z.re = 0} := by
    intro w hw
    change w.re = 0
    have hpw : p w ∈ frontier K := hpc.frontier_preimage_subset K hw
    obtain ⟨r, hr⟩ := hfront (p w) hpw
    have hz := hgeo r (E.symm w) hr
    change (E (E.symm w)).re = 0 at hz
    simpa only [E.apply_symm_apply] using hz
  obtain ⟨ε, hε, hside⟩ := exists_vertical_side_subset_of_frontier_subset_axis V hVo hVn hVfront
  have hsub : M.discCover '' {z : extendedUnitDisc | 0 < ε * (E z).re} ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    have hv := hside hz
    change M.discCover (E.symm (E z)) ∈ K at hv
    simpa only [E.symm_apply_apply] using hv
  have htop := M.areaMeasure_normalized_halfPlane_eq_top Q hQ L hL hgroup ε hε
  exact (not_le_of_gt harea) (htop ▸ measure_mono hsub)

end LowDimensionalTopology.Geometry.Surfaces
