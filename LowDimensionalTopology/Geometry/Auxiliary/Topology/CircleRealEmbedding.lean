module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Circle antipodal equality and genuine lifts of nullhomotopies

The connected circle and the ordinary intermediate value theorem exclude a
continuous embedding in the real line. A separate actual covering homotopy
lift gives a true lift of every supplied nullhomotopic map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- The one-dimensional antipodal equality uses the actual connected circle
and the ordinary intermediate value theorem. -/
theorem continuous_circle_exists_eq_antipodal (f : Circle → ℝ) (hf : Continuous f) :
    ∃ z : Circle, f z = f (-z) := by
  have hn : Continuous (fun z : Circle => f (-z)) := hf.comp continuous_neg
  rcases le_total (f 1) (f (-1)) with hle | hge
  · exact intermediate_value_univ₂ (a := (1 : Circle)) (b := -1) hf hn hle (by simpa using hle)
  · exact intermediate_value_univ₂ (a := (-1 : Circle)) (b := 1) hf hn (by simpa using hge) hge

/-- No actual continuous map of the circle into the real line is injective. -/
theorem not_injective_continuous_circle_real (f : Circle → ℝ) (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  obtain ⟨z, hz⟩ := continuous_circle_exists_eq_antipodal f hf
  have he : z = -z := hinj hz
  have hval : (z : ℂ) = -(z : ℂ) := congrArg (fun u : Circle => (u : ℂ)) he
  have hzero : (z : ℂ) = 0 := by
    have hmul : (2 : ℂ) * (z : ℂ) = 0 := by linear_combination hval
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact Circle.coe_ne_zero z hzero


/-- A nullhomotopic continuous map really lifts through any surjective covering,
by lifting an actual homotopy from a constant map. -/
theorem exists_cover_lift_of_nullhomotopic
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    {p : E → Y} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (c : C(X, Y)) (hnull : c.Nullhomotopic) :
    ∃ f : C(X, E), p ∘ f = c := by
  obtain ⟨y, ⟨H⟩⟩ := hnull
  obtain ⟨z, hz⟩ := hsurj y
  let F := H.symm
  let f₀ : C(X, E) := ContinuousMap.const X z
  have h₀ (x : X) : F (0, x) = p (f₀ x) := (F.apply_zero x).trans hz.symm
  let L := hp.liftHomotopy F.toContinuousMap f₀ h₀
  let f : C(X, E) := L.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  refine ⟨f, ?_⟩
  funext x
  exact (congrFun (hp.liftHomotopy_lifts F.toContinuousMap f₀ h₀) (1, x)).trans (F.apply_one x)

end LowDimensionalTopology.Geometry.Auxiliary.Topology
