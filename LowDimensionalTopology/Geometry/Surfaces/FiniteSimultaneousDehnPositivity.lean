module

public import LowDimensionalTopology.Geometry.Surfaces.DirectionalDehnPowerBoundary
public import LowDimensionalTopology.Geometry.Surfaces.FiniteLinearGrowthThreshold

/-! One fixed actual Dehn twist makes every member of a finite small-crossing
family simultaneously positive on the original boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (c : EssentialSimpleCircle X)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)

local notation "T" => dehnAmbientHomeomorph A hA hAo
local notation "ι" => geometricIntersectionNumber R hg hR hGeom
include ha hcore

/-- Every prescribed real threshold is eventually exceeded by all of the
fixed original coordinates, simultaneously in both signed twist directions. -/
theorem originalThurstonBoundary_finite_twist_powers_eventually_large
    (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ b ∈ F, ι c.freeClass b = 1 ∨ ι c.freeClass b = 2)
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom)
    (hc : 0 < (f.val c.freeClass : ℝ)) (M : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ b ∈ F,
      (M < (f.val (essentialSimpleFreeClassEquiv (T ^ n) b) : ℝ)) ∧
      (M < (f.val (essentialSimpleFreeClassEquiv (T ^ n).symm b) : ℝ)) := by
  apply exists_uniform_nat_threshold_of_linear_growth F (f.val c.freeClass : ℝ) hc
    (fun b => (f.val b : ℝ))
    (fun n b => (f.val (essentialSimpleFreeClassEquiv (T ^ n) b) : ℝ))
    (fun n b => (f.val (essentialSimpleFreeClassEquiv (T ^ n).symm b) : ℝ)) _ M
  intro n hn b hb
  obtain ⟨d, rfl⟩ := Quotient.exists_rep b
  exact originalThurstonBoundary_mul_le_each_dehn_pow_of_small_intersection
    R hg hR hGeom c d (hF d.freeClass hb) A hA hAo a ha hcore hn f hf

/-- For a finite indexed family of actual original simple circles, the
same actual ambient homeomorphism acts on every member. No class-dependent
choice of a twist direction or a power remains in the conclusion. -/
theorem originalThurstonBoundary_finite_circle_twist_powers_eventually_large
    {κ : Type*} [Fintype κ] (L : κ → EssentialSimpleCircle X)
    (hL : ∀ j, ι c.freeClass (L j).freeClass = 1 ∨ ι c.freeClass (L j).freeClass = 2)
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom)
    (hc : 0 < (f.val c.freeClass : ℝ)) (M : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ j : κ,
      (M < (f.val ((L j).mapHomeomorph (T ^ n)).freeClass : ℝ)) ∧
      (M < (f.val ((L j).mapHomeomorph (T ^ n).symm).freeClass : ℝ)) := by
  classical
  let F := Finset.univ.image (fun j => (L j).freeClass)
  have hF : ∀ b ∈ F, ι c.freeClass b = 1 ∨ ι c.freeClass b = 2 := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hL j
  obtain ⟨N, hN, h⟩ := originalThurstonBoundary_finite_twist_powers_eventually_large
    R hg hR hGeom c A hA hAo a ha hcore F hF f hf hc M
  refine ⟨N, hN, fun n hn j => ?_⟩
  exact h n hn (L j).freeClass (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

/-- The same power makes all the original circles positive simultaneously. -/
theorem originalThurstonBoundary_finite_circle_twist_positive
    {κ : Type*} [Fintype κ] (L : κ → EssentialSimpleCircle X)
    (hL : ∀ j, ι c.freeClass (L j).freeClass = 1 ∨ ι c.freeClass (L j).freeClass = 2)
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom)
    (hc : 0 < (f.val c.freeClass : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ ∀ j : κ,
      (0 < (f.val ((L j).mapHomeomorph (T ^ n)).freeClass : ℝ)) ∧
      (0 < (f.val ((L j).mapHomeomorph (T ^ n).symm).freeClass : ℝ)) := by
  obtain ⟨N, hN, h⟩ := originalThurstonBoundary_finite_circle_twist_powers_eventually_large
    R hg hR hGeom c A hA hAo a ha hcore L hL f hf hc 0
  exact ⟨N, hN, h N le_rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller
