module

public import LowDimensionalTopology.Geometry.Surfaces.DiscretelyValuedSpectrum
public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostIntersectionChart
public import Mathlib.Topology.Instances.Rat

/-! Integer lattice values of the actual homogeneous pants costs suffice
for recognition of the whole marked remainder. A common denominator and
positive rational density reduce the geometric classification to discretely
valued nonzero limits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X J : Type} [TopologicalSpace X]
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)

/-- Every positive length and full real twist is an integer. -/
def IntegerPantsParameters (x : P₁) : Prop :=
  (∀ j, ∃ n : ℤ, (x.1 j : ℝ) = (n : ℝ)) ∧ (∀ j, ∃ n : ℤ, x.2 j = (n : ℝ))

/-- Rational positive lengths and full real twists. -/
def RationalPantsParameters (x : P₁) : Prop :=
  ∃ l t : J → ℚ, pantsVector x = (fun j => (l j : ℝ), fun j => (t j : ℝ))

theorem dense_rational_pants_parameters [Fintype J] : Dense {x : P₁ | RationalPantsParameters x} := by
  let c : (J → ℚ) → (J → ℝ) := fun q j => (q j : ℝ)
  have hc : DenseRange c := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hp : DenseRange (Prod.map c c) := hc.prodMap hc
  have ho : IsOpenMap (pantsVector (J := J)) := by
    change IsOpenMap (Prod.map (Pi.map (fun _ : J => (Subtype.val : Ioi (0 : ℝ) → ℝ))) id)
    exact (IsOpenMap.piMap (fun _ => isOpen_Ioi.isOpenMap_subtype_val)
      (Filter.eventually_cofinite.mpr (Set.toFinite _))).prodMap IsOpenMap.id
  have he : {x : P₁ | RationalPantsParameters x} = pantsVector ⁻¹' range (Prod.map c c) := by
    ext x
    constructor
    · rintro ⟨l, t, h⟩
      exact ⟨(l, t), h.symm⟩
    · rintro ⟨⟨l, t⟩, h⟩
      exact ⟨l, t, h.symm⟩
  rw [he]
  exact hp.preimage ho

theorem rational_pants_parameters_scale_to_integer [Fintype J]
    (x : P₁) (hx : RationalPantsParameters x) :
    ∃ r : Ioi (0 : ℝ), IntegerPantsParameters (scalePants r x) := by
  obtain ⟨l, t, hx⟩ := hx
  obtain ⟨N, hN, hn⟩ := exists_positive_common_rational_denominator (Sum.elim l t)
  let r : Ioi (0 : ℝ) := ⟨N, Nat.cast_pos.mpr hN⟩
  have hl (j : J) : (x.1 j : ℝ) = (l j : ℝ) := congrArg (fun z => z.1 j) hx
  have ht (j : J) : x.2 j = (t j : ℝ) := congrArg (fun z => z.2 j) hx
  refine ⟨r, ?_, ?_⟩
  · intro j
    change ∃ n : ℤ, (N : ℝ) * (x.1 j : ℝ) = (n : ℝ)
    rw [hl j]
    exact hn (Sum.inl j)
  · intro j
    change ∃ n : ℤ, (N : ℝ) * x.2 j = (n : ℝ)
    rw [ht j]
    exact hn (Sum.inr j)

namespace PantsSublinearEstimate

variable [Fintype J] {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
  {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)

/-- Integer parameter values need only have some common positive lattice. -/
def integer_discretely_valued : Prop :=
  ∀ x : P₁, IntegerPantsParameters x → WDiscretelyValued (Q.spectrum (pantsVector x))

/-- The fixed quarter lattice is a convenient stronger geometric input. -/
def integer_quarter_valued : Prop :=
  ∀ x : P₁, (∀ j, ∃ n : ℤ, (x.1 j : ℝ) = (n : ℝ)) →
    (∀ j, ∃ n : ℤ, x.2 j = (n : ℝ)) →
    ∀ b, ∃ n : ℤ, (Q.spectrum (pantsVector x) b : ℝ) = (n : ℝ) / 4

theorem integer_discretely_valued_of_quarter (h : Q.integer_quarter_valued) :
    Q.integer_discretely_valued := by
  intro x hx
  exact WDiscretelyValued.of_quarter_values (h x hx.1 hx.2)

/-- Positive homogeneity and one common denominator transfer the integer
condition to every positive rational point, with no uniform lattice assumed. -/
theorem discretely_valued_of_rational_parameters (h : Q.integer_discretely_valued)
    (x : P₁) (hx : RationalPantsParameters x) : WDiscretelyValued (Q.spectrum (pantsVector x)) := by
  obtain ⟨r, hr⟩ := rational_pants_parameters_scale_to_integer x hx
  apply WDiscretelyValued.of_positive_multiple r.val r.property ?_ (h _ hr)
  intro b
  change Q.q b (pantsVector (scalePants r x)) = r.val * Q.q b (pantsVector x)
  rw [pantsVector_scale]
  exact (Q.cost b).smul r.val r.property.le (pantsVector x)

end PantsSublinearEstimate

variable (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
  {e : X ≃ₜ PolygonQuotient g}
  (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
  (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
    Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
  (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hR hGeom
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "W₁" => closure (range (fun p : Ioi (0 : ℝ) × A₀ =>
  Subtype.val (weightedIntersectionSpectrum R hg hR hGeom p)))

namespace PantsSublinearEstimate

variable [Fintype J] [Nonempty J] {a : J → EssentialSimpleFreeClass X}
  {H : ↥(nativeNonnegativeLengthImage R hg hR hA hAlt) ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))}
  (Q : PantsSublinearEstimate _ a H)

/-- Recognizing only discretely valued nonzero remainder limits in the
weighted intersection closure suffices for the entire equality K = B. -/
theorem remainder_eq_of_discretely_valued_limits (a₀ : A₀)
    (hint : Q.integer_discretely_valued)
    (hrecognize : ∀ f : NonzeroNonnegativeSpectrum X,
      π₀ f ∈ C₀ a₀ \ range (I₀ a₀) → WDiscretelyValued f.val → f.val ∈ W₁) :
    C₀ a₀ \ range (I₀ a₀) = B₀ := by
  apply Q.remainder_eq_of_dense_intersection R hg hR hA hAlt hGeom a₀
    {x : P₁ | RationalPantsParameters x} dense_rational_pants_parameters
  intro x hx
  let f : NonzeroNonnegativeSpectrum X :=
    ⟨Q.spectrum (pantsVector x), Q.spectrum_ne_zero R hg hR hA hAlt x⟩
  exact hrecognize f (Q.spectrum_mem_remainder R hg hR hA hAlt a₀ x f rfl)
    (Q.discretely_valued_of_rational_parameters hint x hx)

/-- Fixed quarter-integer values on integer parameters are enough for the
same global identification from discretely valued remainder recognition. -/
theorem remainder_eq_of_quarter_valued_limits (a₀ : A₀)
    (hint : Q.integer_quarter_valued)
    (hrecognize : ∀ f : NonzeroNonnegativeSpectrum X,
      π₀ f ∈ C₀ a₀ \ range (I₀ a₀) → WDiscretelyValued f.val → f.val ∈ W₁) :
    C₀ a₀ \ range (I₀ a₀) = B₀ :=
  Q.remainder_eq_of_discretely_valued_limits R hg hR hA hAlt hGeom a₀
    (Q.integer_discretely_valued_of_quarter hint) hrecognize

end PantsSublinearEstimate
end LowDimensionalTopology.Geometry.Teichmuller
