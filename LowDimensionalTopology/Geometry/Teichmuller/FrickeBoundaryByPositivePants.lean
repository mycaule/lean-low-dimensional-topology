/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickePositivePantsRemainder
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistIntersectionLimit

/-! A local positive-pants cover of the intersection boundary suffices to exclude extra rays. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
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
local notation "N₀" => NonnegativeSpectrum X
local notation "Chart" => Unproved.Teichmuller.NativePantsIntersectionChart R hg hgenus hA hAlt hGeom

/-- The positive pants locus in the cone uses the actual reference surface.
It is not assumed that every spectrum admits such a pants system. -/
def positivePantsLocus : Set (V₀) :=
  {v | ∃ L : J₀ → EssentialSimpleCircle X,
    Function.Injective (fun j => range (L j).val) ∧
    IsGeodesicDecomposingSystem (R := R) (R.hyperbolicOfGenusGeTwo hg hgenus).model
      (range (fun j => range (L j).val)) ∧ ∀ j, 0 < (v.val (L j).freeClass : ℝ)}

theorem isOpen_projective_positivePantsLocus :
    IsOpen (π₀ '' positivePantsLocus R hg hgenus) := by
  apply isOpenMap_projectivizeNonnegativeSpectrum
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨L, hi, hs, hp⟩
  have hlarge : ∀ᶠ w : V₀ in 𝓝 v, ∀ j, 0 < (w.val (L j).freeClass : ℝ) := by
    apply eventually_all.mpr
    intro j
    have hcont : Continuous (fun w : V₀ => (w.val (L j).freeClass : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply _).comp continuous_subtype_val)
    exact hcont.continuousAt.eventually (lt_mem_nhds (hp j))
  exact hlarge.mono fun _ h => ⟨L, hi, hs, h⟩

/-- Conditional only on the proposed pants chart and coverage of the
intersection side. No pants hypothesis on hypothetical extra rays is needed:
the whole remainder is connected and the intersection side is closed. -/
theorem fricke_remainder_eq_of_positive_pants (a₀ : A₀) (H : Chart)
    (hcover : B₀ ⊆ π₀ '' positivePantsLocus R hg hgenus) :
    C₀ a₀ \ range (I₀ a₀) = B₀ := by
  let U := π₀ '' positivePantsLocus R hg hgenus
  let K := C₀ a₀ \ range (I₀ a₀)
  have hsub : B₀ ⊆ K := originalThurstonBoundary_subset_fricke_remainder R hg hgenus hA hAlt hGeom a₀
  have he : K ∩ U ⊆ B₀ := by
    rintro _ ⟨hk, v, ⟨L, hi, hs, hp⟩, rfl⟩
    exact fricke_remainder_mem_of_positive_pants R hg hgenus hA hAlt hGeom a₀ H L hi hs v hk hp
  have ho : IsOpen (B₀)ᶜ := isClosed_closure.isOpen_compl
  have hpc := isPreconnected_fricke_remainder R hg hgenus hA hAlt a₀
  have hun : K ⊆ U ∪ (B₀)ᶜ := fun y _ => (Classical.em (y ∈ B₀)).imp_left (@hcover y)
  have hdis : K ∩ (U ∩ (B₀)ᶜ) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ h => h.2.2 (he ⟨h.1, h.2.1⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp hpc U _ (isOpen_projective_positivePantsLocus
    R hg hgenus) ho hun hdis with h | h
  · exact subset_antisymm (fun _ hy => he ⟨hy, h hy⟩) hsub
  · have hx : projectiveIntersectionSpectrum R hg hgenus hGeom a₀ ∈ B₀ :=
      subset_closure (mem_range_self _)
    exact False.elim (h (hsub hx) hx)

end LowDimensionalTopology.Geometry.Teichmuller
