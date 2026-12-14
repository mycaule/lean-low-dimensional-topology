/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local pants-axis separation theorems of The PaperLib
contributors, google-deepmind/formal-papers commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsIntrinsicBoundary

/-! Three actual embedded circle parametrizations enumerate ALL intrinsic
frontier components in the exact pants-stabilizer quotient. Simplicity
and completeness follow from the real axis separation theorem, rather
than from an assumed pants homeomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace TauCeti.UpperHalfPlane.PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type} [Fintype ι] [Nonempty ι]
  (P : PantsDecomposition Γ ι)

/-- The actual full peripheral period descends to a continuous circle. -/
def pantsOrbitCuffCircle (p : ι) (s : Fin 3) : C(Circle, P.PantsOrbitSpace p) := by
  let ℓ := translationLength (P.isHyperbolic p s)
  let f : ℝ → P.PantsOrbitSpace p := fun t =>
    P.pantsOrbitProj p (geodesicLine (P.axis p s) (t * ℓ))
  have hf : Continuous f := (P.continuous_pantsOrbitProj p).comp
    ((isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const))
  have hper (t : ℝ) : f (t + 1) = f t := by
    change P.pantsOrbitProj p (geodesicLine (P.axis p s) ((t + 1) * ℓ)) = _
    rw [show (t + 1) * ℓ = t * ℓ + ℓ by ring,
      ← P.gen_smul_geodesicLine_axis p s (t * ℓ)]
    exact P.pantsOrbitProj_smul p ⟨P.gen p s, P.gen_mem_pantsSubgroup p s⟩ _
  exact TopologicalSpace.descendPeriodicCircle f hf hper

theorem pantsOrbitCuffCircle_apply_exp (p : ι) (s : Fin 3) (t : ℝ) :
    P.pantsOrbitCuffCircle p s (Circle.exp (2 * Real.pi * t)) =
      P.pantsOrbitProj p
        (geodesicLine (P.axis p s) (t * translationLength (P.isHyperbolic p s))) := by
  unfold pantsOrbitCuffCircle
  rw [TopologicalSpace.descendPeriodicCircle_apply_exp]

/-- The circle image is the whole projected complete axis. -/
theorem pantsOrbitCuffCircle_range (p : ι) (s : Fin 3) :
    range (P.pantsOrbitCuffCircle p s) =
      P.pantsOrbitProj p '' range (geodesicLine (P.axis p s)) := by
  have hℓ : translationLength (P.isHyperbolic p s) ≠ 0 :=
    ne_of_gt (translationLength_pos (P.isHyperbolic p s))
  apply subset_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    let u := t / (2 * Real.pi)
    have htu : 2 * Real.pi * u = t := by dsimp only [u]; field_simp
    rw [← htu, P.pantsOrbitCuffCircle_apply_exp]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro _ ⟨z, ⟨t, rfl⟩, rfl⟩
    refine ⟨Circle.exp (2 * Real.pi * (t / translationLength (P.isHyperbolic p s))), ?_⟩
    rw [P.pantsOrbitCuffCircle_apply_exp, div_mul_cancel₀ _ hℓ]

/-- The actual peripheral clock is primitive in the exact stabilizer:
each circle parametrization traverses its full cuff exactly once. -/
theorem pantsOrbitCuffCircle_injective [DiscreteTopology Γ] (p : ι) (s : Fin 3) :
    Function.Injective (P.pantsOrbitCuffCircle p s) := by
  intro z w hzw
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  obtain ⟨b, rfl⟩ := Circle.exp_surjective w
  let t := a / (2 * Real.pi)
  let u := b / (2 * Real.pi)
  have ha : 2 * Real.pi * t = a := by dsimp only [t]; field_simp
  have hb : 2 * Real.pi * u = b := by dsimp only [u]; field_simp
  rw [← ha, ← hb, P.pantsOrbitCuffCircle_apply_exp,
    P.pantsOrbitCuffCircle_apply_exp] at hzw
  let ℓ := translationLength (P.isHyperbolic p s)
  obtain ⟨γ, hγ⟩ := Quotient.eq''.mp hzw
  change (γ.val : PSL(2, ℝ)) • geodesicLine (P.axis p s) (u * ℓ) =
    geodesicLine (P.axis p s) (t * ℓ) at hγ
  have hmeet : (((1 : P.pantsSubgroup p).val : PSL(2, ℝ)) •
      range (geodesicLine (P.axis p s)) ∩
        (γ.val : PSL(2, ℝ)) • range (geodesicLine (P.axis p s))).Nonempty := by
    refine ⟨geodesicLine (P.axis p s) (t * ℓ), ?_, ?_⟩
    · simpa only [OneMemClass.coe_one, Subgroup.coe_one, one_smul] using mem_range_self (t * ℓ)
    · exact ⟨_, ⟨u * ℓ, rfl⟩, hγ⟩
  have hcyc : γ.val ∈ Subgroup.zpowers (P.gen p s) := by
    simpa only [OneMemClass.coe_one, inv_one, one_mul] using
      (P.cuffAxis_inter_iff_pantsSubgroup p |>.mp hmeet).2
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hcyc
  rw [← hn, P.gen_zpow_smul_geodesicLine_axis] at hγ
  have hparam := geodesicLine_injective (P.axis p s) hγ
  have hℓ : ℓ ≠ 0 := ne_of_gt (translationLength_pos (P.isHyperbolic p s))
  have htu : t = u + n := by
    apply mul_right_cancel₀ hℓ
    nlinarith only [hparam]
  rw [← ha, ← hb]
  exact TopologicalSpace.circleExp2Pi_eq_iff.mpr ⟨n, htu⟩

theorem pantsOrbitCuffCircle_pairwise_disjoint [DiscreteTopology Γ] (p : ι) :
    Pairwise fun s t : Fin 3 =>
      Disjoint (range (P.pantsOrbitCuffCircle p s)) (range (P.pantsOrbitCuffCircle p t)) := by
  simp only [P.pantsOrbitCuffCircle_range]
  exact P.pantsOrbit_peripheral_axes_pairwise_disjoint p

theorem pantsOrbitCuffCircle_ranges_injective [DiscreteTopology Γ] (p : ι) :
    Function.Injective (fun s : Fin 3 => range (P.pantsOrbitCuffCircle p s)) := by
  intro s t hst
  by_contra hne
  have hdis := P.pantsOrbitCuffCircle_pairwise_disjoint p hne
  change Disjoint (range (P.pantsOrbitCuffCircle p s))
    (range (P.pantsOrbitCuffCircle p t)) at hdis
  change range (P.pantsOrbitCuffCircle p s) = range (P.pantsOrbitCuffCircle p t) at hst
  rw [hst] at hdis
  have hx : P.pantsOrbitCuffCircle p t 1 ∈ range (P.pantsOrbitCuffCircle p t) := mem_range_self 1
  rw [disjoint_self.mp hdis] at hx
  exact hx

/-- All three actual full cuff circles exhaust the intrinsic frontier. -/
theorem pantsOrbitCuffCircle_iUnion_range [DiscreteTopology Γ] (p : ι) :
    (⋃ s : Fin 3, range (P.pantsOrbitCuffCircle p s)) = frontier (P.pantsOrbitKernel p) := by
  simp only [P.pantsOrbitCuffCircle_range]
  exact (P.pantsOrbitKernel_frontier_eq_iUnion_axes p).symm

/-- Every full cuff image is precisely the intrinsic frontier component
through each of its points. -/
theorem pantsOrbitCuffCircle_connectedComponentIn [DiscreteTopology Γ]
    (p : ι) (s : Fin 3) {x : P.PantsOrbitSpace p}
    (hx : x ∈ range (P.pantsOrbitCuffCircle p s)) :
    connectedComponentIn (frontier (P.pantsOrbitKernel p)) x =
      range (P.pantsOrbitCuffCircle p s) := by
  let C := fun t : Fin 3 => range (P.pantsOrbitCuffCircle p t)
  have hdis : (range C).Pairwise Disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact P.pantsOrbitCuffCircle_pairwise_disjoint p (fun he => hij (congrArg C he))
  have hcompact (A : Set (P.PantsOrbitSpace p)) (hA : A ∈ range C) : IsCompact A := by
    obtain ⟨i, rfl⟩ := hA
    exact isCompact_range (P.pantsOrbitCuffCircle p i).continuous
  have hconn (A : Set (P.PantsOrbitSpace p)) (hA : A ∈ range C) : IsPreconnected A := by
    obtain ⟨i, rfl⟩ := hA
    exact isPreconnected_range (P.pantsOrbitCuffCircle p i).continuous
  have hU : ⋃₀ range C = frontier (P.pantsOrbitKernel p) := by
    rw [sUnion_range]
    exact P.pantsOrbitCuffCircle_iUnion_range p
  rw [← hU]
  exact LowDimensionalTopology.Geometry.Surfaces.connectedComponentIn_sUnion_eq_of_finite_compact_disjoint
    (range C) (finite_range C) hdis hcompact hconn (mem_range_self s) hx

/-- Exactly three labeled full circle images give ALL intrinsic boundary
components; the complement classification is not a premise. -/
theorem pantsOrbitCuffCircle_frontier_census [DiscreteTopology Γ] (p : ι) :
    range (fun s : Fin 3 => range (P.pantsOrbitCuffCircle p s)) =
      {C | ∃ x ∈ frontier (P.pantsOrbitKernel p),
        connectedComponentIn (frontier (P.pantsOrbitKernel p)) x = C} := by
  apply subset_antisymm
  · rintro _ ⟨s, rfl⟩
    let x := P.pantsOrbitCuffCircle p s 1
    have hx : x ∈ range (P.pantsOrbitCuffCircle p s) := mem_range_self 1
    refine ⟨x, ?_, P.pantsOrbitCuffCircle_connectedComponentIn p s hx⟩
    rw [← P.pantsOrbitCuffCircle_iUnion_range p]
    exact mem_iUnion.mpr ⟨s, hx⟩
  · rintro C ⟨x, hx, rfl⟩
    rw [← P.pantsOrbitCuffCircle_iUnion_range p] at hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    exact ⟨s, (P.pantsOrbitCuffCircle_connectedComponentIn p s hs).symm⟩

/-- The number three counts actual intrinsic frontier components. -/
theorem pantsOrbit_frontier_components_ncard [DiscreteTopology Γ] (p : ι) :
    {C | ∃ x ∈ frontier (P.pantsOrbitKernel p),
      connectedComponentIn (frontier (P.pantsOrbitKernel p)) x = C}.ncard = 3 := by
  rw [← P.pantsOrbitCuffCircle_frontier_census p,
    ncard_range_of_injective (P.pantsOrbitCuffCircle_ranges_injective p)]
  simp

end TauCeti.UpperHalfPlane.PantsDecomposition
