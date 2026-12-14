/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsPureTwistCost
public import LowDimensionalTopology.Geometry.Teichmuller.ProperHomogeneousCost

/-! The entire positive sublinear spectrum is a closed copy of length and twist coordinates inside the positive cuff locus. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X J : Type} [TopologicalSpace X]
local notation "T₁" => J → ℝ
local notation "G₁" => T₁ × T₁
local notation "P₁" => (J → Ioi (0 : ℝ)) × T₁
local notation "A₁" => EssentialSimpleFreeClass X
local notation "N₁" => NonnegativeSpectrum X

namespace PantsSublinearEstimate

variable [Fintype J] {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
    {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)

variable (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ B : ℝ, IsCompact {x : D | ∑ b ∈ F, (x.val b : ℝ) ≤ B})


/-- Retain the signed first block on the full real vector space, so that
closedness can be proved before restricting the lengths to be positive. -/
def extendedGraph (z : G₁) : T₁ × N₁ := (z.1, Q.spectrum z)

include hF in
theorem extendedGraph_proper : IsProperMap Q.extendedGraph := by
  let mass (y : T₁ × N₁) : ℝ := ‖y.1‖ + ∑ b ∈ F, (y.2 b : ℝ)
  have hc : Continuous mass := by unfold mass; fun_prop
  apply isProperMap_of_comp_of_t2
    (continuous_fst.prodMk Q.continuous_spectrum) hc
  apply isProperMap_of_positive_homogeneous
  · exact hc.comp (continuous_fst.prodMk Q.continuous_spectrum)
  · rintro ⟨l, t⟩ h
    change 0 < ‖l‖ + Q.totalCost F (l, t)
    by_cases hl : l = 0
    · subst l
      rw [norm_zero, zero_add]
      exact Q.pure_twist_pos F hF t (fun ht => h (Prod.ext rfl ht))
    exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hl) ((Q.totalCost_sublinear F).nonneg _)
  · intro r hr x
    change ‖r • x.1‖ + Q.totalCost F (r • x) = r * (‖x.1‖ + Q.totalCost F x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
      (Q.totalCost_sublinear F).smul r hr, mul_add]

/-- The relative target contains every nonnegative spectrum positive at
the named cuffs. No restriction to a proposed boundary is used. -/
def positiveTarget (a : J → A₁) := {w : N₁ | ∀ j, 0 < (w (a j) : ℝ)}

def positiveMap (x : P₁) : ↥(positiveTarget a) :=
  ⟨Q.spectrum (pantsVector x), fun j => by rw [Q.spectrum_cuff]; exact (x.1 j).property⟩

theorem continuous_positiveMap : Continuous Q.positiveMap :=
  (Q.continuous_spectrum.comp continuous_pantsVector).subtype_mk _

include hF in
/-- Closedness also rules out spurious limiting spectra with positive
lengths but twists escaping to infinity. -/
theorem positiveMap_isClosedEmbedding : IsClosedEmbedding Q.positiveMap := by
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨Q.continuous_positiveMap, fun _ _ he => Q.spectrum_injective F hF (congrArg Subtype.val he),
      fun S hS => ?_⟩
  let g (w : positiveTarget a) : T₁ × N₁ := (fun j => w.val (a j), w.val)
  have hg : Continuous g :=
    (continuous_pi fun j => continuous_subtype_val.comp
      ((continuous_apply (a j)).comp continuous_subtype_val)).prodMk continuous_subtype_val
  have hV : IsEmbedding (pantsVector (J := J)) :=
    (IsEmbedding.piMap (fun _ => IsEmbedding.subtypeVal)).prodMap IsEmbedding.id
  obtain ⟨U, hU, rfl⟩ := hV.isInducing.isClosed_iff.mp hS
  have he : Q.positiveMap '' (pantsVector ⁻¹' U) = g ⁻¹' (Q.extendedGraph '' U) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨pantsVector x, hx, Prod.ext (funext fun j => (Q.spectrum_cuff x j).symm) rfl⟩
    · rintro ⟨⟨l, t⟩, hu, h⟩
      have hl : l = fun j => (w.val (a j) : ℝ) := congrArg Prod.fst h
      subst l
      exact ⟨(fun j => ⟨_, w.property j⟩, t), hu, Subtype.ext (congrArg Prod.snd h)⟩
  rw [he]
  exact ((Q.extendedGraph_proper F hF).isClosedMap _ hU).preimage hg

include hF in
theorem isEmbedding_spectrum : IsEmbedding (fun x : P₁ => Q.spectrum (pantsVector x)) :=
  IsEmbedding.subtypeVal.comp (Q.positiveMap_isClosedEmbedding F hF).isEmbedding

end PantsSublinearEstimate

end LowDimensionalTopology.Geometry.Teichmuller
