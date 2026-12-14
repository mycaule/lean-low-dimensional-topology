/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeMumfordSequentialCompactnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderScaling
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrumCompactification

/-! Uniform bounds on any finite family after positive smooth remarking in the thick part. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
local notation "K₀" => (fun a₀ => C₀ a₀ \ range (I₀ a₀))


local notation "N₀" => NonnegativeSpectrum X

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


set_option quotPrecheck false in
local notation "T₁" => TeichmullerSpace.{0,0} R
local notation "ℓ" => markedLengthSpectrum R hg hgenus

/-- One bound for all thick metrics, with one smooth positive change of
marking for the whole test family. -/
theorem thick_finite_marking_bound (δ : ℝ) (hδ : 0 < δ) (F : Finset A₀) :
    ∃ B : ℝ, ∀ t : T₁, (∀ b, δ < (ℓ t b : ℝ)) →
      ∃ u : OrientedSurfaceAut R, ∀ b ∈ F, (ℓ (u • t) b : ℝ) ≤ B := by
  classical
  by_contra! h
  choose t ht hu using fun n : ℕ => h (n : ℝ)
  choose m hm using fun n => Quotient.exists_rep (t n)
  have hm' (n) : TeichmullerSpace.mk (m n) = t n := hm n
  obtain ⟨σ, hσ, χ, hχ⟩ := ThickMarking.bounded_spectra R hg hgenus M₁ m
    (exists_homeomorph_realizing_deck_automorphism R hg hgenus M₁) hδ
    (by intro n b; rw [hm']; exact ht n b)
  choose C hC using hχ
  obtain ⟨B,hB⟩ := (F.finite_toSet.image C).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt B
  obtain ⟨u,he⟩ := Quotient.exists_rep (χ n)
  have he' : MappingClassGroup.mk u = χ n := he
  obtain ⟨b,hb,hb'⟩ := hu (σ n) u
  have hl := (hC b n).2
  rw [hm', ← he'] at hl
  have hu' : (ℓ (u • t (σ n)) b : ℝ) ≤ C b := hl
  exact hb'.not_ge ((hu'.trans (hB (mem_image_of_mem C hb))).trans
    (hn.le.trans (Nat.cast_le.mpr (hσ.id_le n))))

/-- A fixed filling test family detects every added spectrum, in every
positive smooth marking. The inequality is obtained before projectivizing. -/
theorem exists_uniform_remainder_test (a₀ : A₀) :
    ∃ F : Finset A₀, ∀ f : V₀, π₀ f ∈ K₀ a₀ → ∀ u : OrientedSurfaceAut R,
      ∃ b ∈ F, 0 < (f.val ((essentialSimpleFreeClassEquiv u.toHomeomorph).symm b) : ℝ) := by
  obtain ⟨F,hF⟩ := exists_markedLengthSpectrum_finite_domination_of_geometric_bound R hg hgenus
    (fillingLengthBoundInGenus_proved g hg)
  refine ⟨F,?_⟩
  intro f hf u
  let := nativeFrickeTopology hA
  let σ := (essentialSimpleFreeClassEquiv u.toHomeomorph).symm
  obtain ⟨l,hn,_,ht⟩ := exists_fricke_remainder_scaled_limit R hg hgenus hA hAlt a₀ f hf
  let : l.NeBot := hn
  by_contra! h
  apply f.property
  funext b
  obtain ⟨a,rfl⟩ := σ.surjective b
  obtain ⟨C,_,hC⟩ := hF a
  have hs := (tendsto_finsetSum F (fun j _ => ht (σ j))).const_mul C
  have ha := le_of_tendsto_of_tendsto (ht (σ a)) hs (Eventually.of_forall (fun z => by
    let t := (nativeFrickeHomeomorph hA hAlt).symm z.2
    have he (c : A₀) : (ℓ (u • t) c : ℝ) = (L₀ z.2 (σ c) : ℝ) :=
      congrArg (fun w : N₀ => (w c : ℝ)) (markedLengthSpectrum_smul R hg hgenus u t)
    have hh := hC (u • t)
    simp_rw [he] at hh
    dsimp only
    rw [← Finset.mul_sum, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hh z.1.property.le))
  have hz : ∑ j ∈ F, (f.val (σ j) : ℝ) = 0 :=
    Finset.sum_eq_zero (fun j hj => le_antisymm (h j hj) (f.val (σ j)).property)
  rw [hz, mul_zero] at ha
  exact Subtype.ext (le_antisymm ha (f.val (σ a)).property)

end LowDimensionalTopology.Geometry.Teichmuller
