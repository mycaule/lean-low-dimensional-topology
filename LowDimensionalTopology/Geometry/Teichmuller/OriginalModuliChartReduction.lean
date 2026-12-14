/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliOrbifoldChart

/-! From a finite linear quotient in ordinary complex coordinates to a
zero-locus chart on the original moduli space, with its precise sections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ p)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "Q" => CompactGenusModuliSpace g
local notation "hfree" =>
  @LiZhongQC.s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => TeichmullerSpace.bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp


open TeichmullerSpace
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "D" => Set.range Bers

local notation "π" => originalModuliAmbientProjection R hg hgenus hΓ hp


/-- The outstanding finite invariant theory input, phrased entirely for
linear actions on open subsets of a complex vector space. The last clause
asks for local extensions of invariant scalar functions to the ambient space. -/
def FiniteLinearAnalyticRealization (d : ℕ) : Prop :=
  ∀ (V : Set (Fin d → ℂ)) (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))),
    IsOpen V → 0 ∈ V → (K : Set ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))).Finite →
    (∀ k : K, MapsTo (k : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) V V) →
    ∃ (n r : ℕ) (W : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → Fin r → ℂ)
      (a : (Fin d → ℂ) → Fin n → ℂ),
      IsOpen W ∧ AnalyticOnNhd ℂ F W ∧ AnalyticOnNhd ℂ a V ∧
      (∃ q : V → {w : Fin n → ℂ | w ∈ W ∧ F w = 0},
        IsQuotientMap q ∧ (∀ x, (q x).val = a x.val) ∧
          ∀ x y : V, q x = q y ↔ ∃ k : K,
            (k : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) x.val = y.val) ∧
      ∀ (T : Set (Fin d → ℂ)), IsOpen T → T ⊆ V →
        (∀ k : K, MapsTo (k : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) T T) →
        ∀ b : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ b T →
          (∀ k : K, ∀ x ∈ T, b ((k : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) x) = b x) →
          ∀ x ∈ T, ∃ (B : Set (Fin n → ℂ)) (H : (Fin n → ℂ) → ℂ),
            IsOpen B ∧ B ⊆ W ∧ a x ∈ B ∧ AnalyticOnNhd ℂ H B ∧
            ∀ y ∈ T, a y ∈ B → H (a y) = b y

private theorem quotient_comparison {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → B} {g : A → C} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : B ≃ₜ C, ∀ x, e (f x) = g x := by
  choose s hs using hf.surjective
  choose t ht using hg.surjective
  have h1 (x : A) : g (s (f x)) = g x := (h _ _).mp (hs _)
  have h2 (x : A) : f (t (g x)) = f x := (h _ _).mpr (ht _)
  exact ⟨{ toFun := g ∘ s, invFun := f ∘ t
           left_inv := fun x => (h2 _).trans (hs x)
           right_inv := fun x => (h1 _).trans (ht x)
           continuous_toFun := hf.continuous_iff.mpr (by
             rw [show (g ∘ s) ∘ f = g from funext h1]
             exact hg.continuous)
           continuous_invFun := hg.continuous_iff.mpr (by
             rw [show (f ∘ t) ∘ g = f from funext h2]
             exact hf.continuous) }, h1⟩

private theorem chart_open_preimage {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {V : Set Y} {L : Y → Z} (ho : IsOpen V)
    (hq : IsOpenQuotientMap (fun x : V => (⟨L x, mem_image_of_mem _ x.property⟩ : L '' V)))
    {S : Set Z} (hS : IsOpen S) : IsOpen (V ∩ L ⁻¹' S) := by
  have hc : ContinuousOn L V :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hq.continuous)
  exact hc.isOpen_inter_preimage ho hS

theorem originalModuli_chart_of_linear_realization
    (hlin : FiniteLinearAnalyticRealization (3*g-3)) (m : Q) :
    HasOriginalModuliFiniteAnalyticChart R hg hgenus hΓ hp m := by
  classical
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  obtain ⟨V, K, L, hV, hzero, hL, ho, hfin, hinv, hq, horb, hsec⟩ :=
    exists_originalModuli_linear_quotient R hg hgenus hΓ hp m
  let U := L '' V
  let q : V → U := fun x => ⟨L x, mem_image_of_mem _ x.property⟩
  have hm : m ∈ U := ⟨0, hzero, hL⟩
  have hor (x y : V) : q x = q y ↔ ∃ k : K, (k : E ≃L[ℂ] E) x.val = y.val :=
    Subtype.ext_iff.trans (horb x x.property y y.property)
  obtain ⟨n, r, W, F, a, hw, hf, ha, ⟨q', hq', hval, heq⟩, hext⟩ :=
    hlin V K hV hzero hfin hinv
  obtain ⟨e, he⟩ := quotient_comparison (f := q) hq.isQuotientMap hq'
    (fun x y => (hor x y).trans (heq x y).symm)
  have hv (x : V) : a x.val = (e (q x)).val := by rw [he, hval]
  refine ⟨U, ho, hm, V, hV, hzero, K, q, n, r, W, F, a, e,
    hfin, hinv, hq.isQuotientMap, Subtype.ext hL, hor, hw, hf, ha, hv, ?_⟩
  intro S hS hSU f
  let f' := fun x : Q => if h : x ∈ S then f ⟨x, h⟩ else 0
  let T := V ∩ L ⁻¹' S
  have hT : IsOpen T := chart_open_preimage hV hq hS
  have hv' (x : E) (hx : x ∈ T) :
      (e ⟨L x, hSU hx.2⟩).val = a x := (hv ⟨x, hx.1⟩).symm
  have he' (k : K) (x : E) (hx : x ∈ T) : L ((k : E ≃L[ℂ] E) x) = L x :=
    ((horb x hx.1 _ (hinv k hx.1)).mpr ⟨k, rfl⟩).symm
  change (∀ z ∈ D, π z ∈ S → AnalyticAt ℂ (f' ∘ π) z) ↔ _
  rw [hsec S hSU f']
  constructor
  · intro h x
    obtain ⟨w, hw', hx⟩ := hSU x.property
    obtain ⟨x, hx'⟩ := x
    change L w = x at hx
    subst x
    have hwT : w ∈ T := ⟨hw', hx'⟩
    have hti (k : K) : MapsTo (k : E ≃L[ℂ] E) T T := by
      intro y hy
      exact ⟨hinv k hy.1, show L _ ∈ S by rw [he' k y hy]; exact hy.2⟩
    obtain ⟨B, H, hB, hBW, hwb, hH, hb⟩ := hext T hT inter_subset_left hti (f' ∘ L)
      (fun y hy => h y hy.1 hy.2) (fun k y hy => congrArg f' (he' k y hy)) w hwT
    refine ⟨B, H, hB, hBW, ?_, hH, ?_⟩
    · exact (hv' w hwT).symm ▸ hwb
    rintro ⟨y, hy⟩
    obtain ⟨v, hv, hve⟩ := hSU hy
    subst y
    have hvt : v ∈ T := ⟨hv, hy⟩
    change (e ⟨L v, _⟩).val ∈ B → H (e ⟨L v, _⟩).val = _
    rw [hv' v hvt]
    intro hvb
    exact (hb v hvt hvb).trans (dite_eq_left hy)
  intro h w hw' hws
  have hwt : w ∈ T := ⟨hw', hws⟩
  obtain ⟨B, H, hB, _, hwB, hH, hh⟩ := h ⟨L w, hws⟩
  have hwB' : a w ∈ B := (hv' w hwt) ▸ hwB
  apply ((hH _ hwB').comp (ha w hw')).congr
  filter_upwards [hT.mem_nhds hwt, (ha w hw').continuousAt.preimage_mem_nhds
    (hB.mem_nhds hwB')] with y hy hyB
  have hys : L y ∈ S := hy.2
  have hy' := hh ⟨L y, hys⟩
  change (e ⟨L y, _⟩).val ∈ B → H (e ⟨L y, _⟩).val = _ at hy'
  rw [hv' y hy] at hy'
  simpa only [Function.comp_apply, f', dite_eq_left hys] using hy' hyB

end LowDimensionalTopology.Geometry.Teichmuller
