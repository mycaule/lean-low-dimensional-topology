/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicAbelianSlope
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CompactOpenFrontierValues

/-! An abelian original hyperbolic surface containing a genuine closed
geodesic has a continuous open real coordinate which vanishes on every
original closed geodesic. A compact region with genuine geodesic frontier
is consequently impossible. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- The signed slope descends through the actual original covering. It is
continuous and open on the whole original quotient, and every original
closed geodesic lies in its zero set. -/
theorem HyperbolicSurfaceModel.exists_open_coordinate_zero_on_closed_geodesics_of_abelian
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (hcomm : ∀ f g : M.group, Commute f g) :
    ∃ F : C(X, ℝ), IsOpenMap F ∧
      ∀ r : OriginalClosedGeodesic M, ∀ x ∈ range r.curve, F x = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, _hcovA, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  have hAmem : discCayleyMobius A ∈ M.group :=
    M.cayley_conjugate_mem_group_of_deck A ((hΓ A).mp hAΓ)
  have hc (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hBΓ : B ∈ Γ) :
      Commute (realSLMobius A) (realSLMobius B) := by
    have hBmem : discCayleyMobius B ∈ M.group :=
      M.cayley_conjugate_mem_group_of_deck B ((hΓ B).mp hBΓ)
    have h := congrArg Subtype.val (hcomm ⟨_, hAmem⟩ ⟨_, hBmem⟩).eq
    change discCayleyMobius A * discCayleyMobius B =
      discCayleyMobius B * discCayleyMobius A at h
    have hh := congrArg (fun f : complexMobiusGroup => cayleyMobius⁻¹ * f * cayleyMobius) h
    change realSLMobius A * realSLMobius B = realSLMobius B * realSLMobius A
    simpa only [discCayleyMobius, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
      inv_mul_cancel, mul_one] using hh
  obtain ⟨S, k, hk, hk1, hn, _hact⟩ := realSLMobius_hyperbolic_normalizer A hA htA
  have haxis := hHyperbolicAxis_normalizer_carrier A hA htA S k hk hk1 hn
  let I : C(ℍ, ℝ) := ⟨fun z => (S • z : ℍ).re / (S • z : ℍ).im,
    halfPlane_signedSlope_continuous.comp (Homeomorph.smul S : ℍ ≃ₜ ℍ).continuous⟩
  have hIo : IsOpenMap I := halfPlane_signedSlope_isOpenMap.comp
    (Homeomorph.smul S : ℍ ≃ₜ ℍ).isOpenMap
  let p : C(ℍ, X) := ⟨M.halfPlaneCover, M.halfPlaneCover_covering.continuous⟩
  have hpq : Topology.IsQuotientMap p :=
    M.halfPlaneCover_covering.isQuotientMap M.halfPlaneCover_surjective
  have hfactor : Function.FactorsThrough I p := by
    intro z w hzw
    obtain ⟨B, hBΓ, hBw⟩ := (hp.2.2.2 z w).mp hzw
    have hI := realSL_signedSlope_invariant_of_commute A B S hA htA k hk hn (hc B hBΓ) z
    change I (B • z) = I z at hI
    rw [hBw] at hI
    exact hI.symm
  let F : C(X, ℝ) := hpq.lift I hfactor
  have hproj (z : ℍ) : F (p z) = I z :=
    congrArg (fun f : C(ℍ, ℝ) => f z) (hpq.lift_comp I hfactor)
  have hFo : IsOpenMap F := by
    intro U hU
    have he : F '' U = I '' (p ⁻¹' U) := by
      ext a
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective x
        have hzU : z ∈ p ⁻¹' U := by
          change M.halfPlaneCover z ∈ U
          rw [hz]
          exact hx
        exact ⟨z, hzU, (hproj z).symm.trans (congrArg F hz)⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨p z, hz, hproj z⟩
    rw [he]
    exact hIo _ (hU.preimage p.continuous)
  refine ⟨F, hFo, ?_⟩
  intro r x hx
  obtain ⟨B, hBΓ, hcovB, hB, htB⟩ := r.exists_actual_hyperbolic_cover hp
  have heAxis := hyperbolicAxis_eq_of_projective_commute A B hA hB htA htB (hc B hBΓ)
  rw [r.trace_eq_axis_image_of_covers hp B hBΓ hB htB hcovB] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← heAxis, haxis] at hz
  change F (p z) = 0
  rw [hproj]
  change (S • z : ℍ).re / (S • z : ℍ).im = 0
  rw [hz, zero_div]

/-- An abelian original hyperbolic quotient cannot have a nonempty open
region with compact closure and genuine closed-geodesic frontier, once it
contains one such actual geodesic. -/
theorem HyperbolicSurfaceModel.not_abelian_of_compact_geodesic_frontier
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty)
    (hcompact : IsCompact (closure U)) (q : OriginalClosedGeodesic M)
    (hfront : ∀ x ∈ frontier U, ∃ r : OriginalClosedGeodesic M, x ∈ range r.curve) :
    ¬ ∀ f g : M.group, Commute f g := by
  intro hcomm
  obtain ⟨F, hFo, hF⟩ := M.exists_open_coordinate_zero_on_closed_geodesics_of_abelian q hcomm
  apply Geometry.Auxiliary.Topology.openMap_not_constant_on_frontier
    hU hne hcompact F.continuous hFo 0
  intro x hx
  obtain ⟨r, hr⟩ := hfront x hx
  exact hF r x hr

end LowDimensionalTopology.Geometry.Surfaces
