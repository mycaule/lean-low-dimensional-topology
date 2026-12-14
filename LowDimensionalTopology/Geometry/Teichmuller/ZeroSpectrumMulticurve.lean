/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.DiscreteRemainderThinPart
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsFiniteness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MaximalFillingIntersection

/-! A finite maximal disjoint family among the zero coordinates of an arbitrary spectrum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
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
local notation "D₀" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "Y₀" => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


set_option quotPrecheck false in
local notation "T₁" => TeichmullerSpace.{0,0} R
local notation "ℓ" => markedLengthSpectrum R hg hgenus

/-- The intersection-zero formulation uses actual unoriented simple
classes. Finiteness follows by realizing them simultaneously as geodesics. -/
theorem exists_disjoint_simple_representatives (S : Set A₀)
    (hS : S.Pairwise (fun a b => ι a b = 0)) :
    ∃ c : A₀ → EssentialSimpleCircle X, (∀ a, (c a).freeClass = a) ∧
      IsMulticurve (c '' S) ∧ IsSimpleGeodesicFamily M₁ ((fun a => range (c a).val) '' S) := by
  classical
  let := R.t2Space
  choose q c hq hc he using choose_simple_representative R hg hgenus M₁
  have hp (a b : A₀) (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b) :
      Disjoint (range (c a).val) (range (c b).val) := by
    have hne : range (q a).curve ≠ range (q b).curve := by
      intro h
      exact hn ((he a).symm.trans (((c a).freeClass_eq_of_range_eq (c b)
        ((hc a).trans (h.trans (hc b).symm))).trans (he b)))
    have hi := (q a).intersection_ncard_eq_geometricIntersectionNumber R hg hgenus hGeom (q b)
      (hq a) (hq b) hne (c a) (c b) (hc a) (hc b)
    rw [he,he,hS ha hb hn] at hi
    rw [hc,hc]
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => hi.not_gt
      ((Set.ncard_pos ((q a).finite_inter_of_trace_ne _ hne)).mpr ⟨_,h₁,h₂⟩)
  have hC : IsMulticurve (c '' S) := by
    constructor
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hn
      exact hp a b ha hb (fun h => hn (congrArg c h))
    · rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ h
      exact congrArg c ((he a).symm.trans (h.trans (he b)))
  refine ⟨c,he,hC,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact ⟨q a,hq a,(hc a).symm⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
    exact hp a b ha hb (fun e => h (congrArg (fun j => range (c j).val) e))

theorem finite_disjoint_simple_classes (S : Set A₀)
    (hS : S.Pairwise (fun a b => ι a b = 0)) : S.Finite := by
  obtain ⟨c,he,hC,_⟩ := exists_disjoint_simple_representatives R hg hgenus hGeom S hS
  exact Set.Finite.of_finite_image (original_isMulticurve_finite R hg hgenus hC)
    (fun a _ b _ h => (he a).symm.trans ((congrArg EssentialSimpleCircle.freeClass h).trans (he b)))

theorem exists_maximal_disjoint_zero_classes (f : N₀) :
    ∃ S : Finset A₀, (∀ b ∈ S, (f b : ℝ) = 0) ∧
      (S : Set A₀).Pairwise (fun a b => ι a b = 0) ∧
      ∀ b, (f b : ℝ) = 0 → (∀ a ∈ S, ι b a = 0) → b ∈ S := by
  classical
  let P (U : Set A₀) := (∀ b ∈ U, (f b : ℝ) = 0) ∧ U.Pairwise (fun a b => ι a b = 0)
  have hchain : ∀ C ⊆ {U | P U}, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ U ∈ {U | P U}, ∀ V ∈ C, V ⊆ U := by
    intro C hC hc _
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    · intro b hb
      obtain ⟨U,hU,hu⟩ := mem_sUnion.mp hb
      exact (show P U from hC hU).1 b hu
    · intro a ha b hb hne
      obtain ⟨U,hU,hu⟩ := mem_sUnion.mp ha
      obtain ⟨V,hV,hv⟩ := mem_sUnion.mp hb
      rcases hc.total hU hV with h | h
      · exact (show P V from hC hV).2 (h hu) hv hne
      · exact (show P U from hC hU).2 hu (h hv) hne
  obtain ⟨U,_,hu⟩ := zorn_subset_nonempty {U | P U} hchain ∅
    (show P ∅ by simp [P])
  have hU : P U := hu.1
  have hf := finite_disjoint_simple_classes R hg hgenus hGeom U hU.2
  refine ⟨hf.toFinset,?_,?_,?_⟩
  · simpa only [hf.mem_toFinset] using hU.1
  · simpa only [hf.coe_toFinset] using hU.2
  intro b hb hi
  rw [hf.mem_toFinset]
  have hins : P (insert b U) := by
    constructor
    · exact forall_mem_insert.mpr ⟨hb,hU.1⟩
    · intro x hx y hy hne
      rcases mem_insert_iff.mp hx with rfl | hxU
      · rcases mem_insert_iff.mp hy with rfl | hy
        · exact False.elim (hne rfl)
        · exact hi y (hf.mem_toFinset.mpr hy)
      · rcases mem_insert_iff.mp hy with rfl | hy
        · rw [geometricIntersectionNumber_symm]
          exact hi x (hf.mem_toFinset.mpr hxU)
        · exact hU.2 hxU hy hne
  exact hu.2 hins (subset_insert _ _) (mem_insert _ _)

end LowDimensionalTopology.Geometry.Teichmuller
