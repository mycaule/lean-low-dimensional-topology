/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.ConnectedInvariantAxisCrossing
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.PositiveTranslationLength
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedLiftDeckActions
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.PureHyperbolicSharpness

/-! The exact lifted variational formula on a line crossing the original
period axis. The actual target deck transformation is produced from the
covering lift. Its axis pulls back to a connected invariant set, which
meets the given original crossing line. Thus the entire full free-class
length is the attained minimum of the prescribed lifted displacements. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

private theorem metricTranslationLength_le_displacement (D : Deck) (z : ℍ) :
    hTranslationLength (hSLIsometry D) ≤ dist z (D • z) := by
  change sInf (range (fun w : ℍ => dist w (D • w))) ≤ _
  exact csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩ ⟨z, rfl⟩

private theorem covering_lift_covers
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : ℍ → X} {q : ℍ → Y} (m : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : IsLift p q m F) (D E : Deck)
    (hDE : ∀ z, F (D • z) = E • F z) (τ : Loop X) (hcov : Covers p D τ) :
    Covers q E ⟨m τ.1, τ.2.map m.continuous⟩ := by
  obtain ⟨c, hc, hpc, hend⟩ := hcov
  refine ⟨F ∘ c, F.continuous.comp_continuousOn hc, ?_, ?_⟩
  · intro t ht
    change q (F (c t)) = _
    rw [hF, hpc t ht, Path.extend_apply _ ht, Path.extend_apply _ ht]
    rfl
  · change F (c 1) = E • F (c 0)
    rw [hend, hDE]

set_option backward.isDefEq.respectTransparency false in
/-- The length of the actual transported full free class is bounded by
every lifted displacement on the prescribed transverse line, and equality
occurs on that SAME line. The original period is never made primitive. -/
theorem lifted_freeHomotopyLength_eq_attained_displacement
    {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [CompactSpace Y]
    {Γ Δ : Subgroup Deck} {p : ℍ → X} {q : ℍ → Y}
    (hp : IsUniformization Γ p) (hq : IsUniformization Δ q)
    (m : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ) (hF : IsLift p q m F)
    (D : Deck) (hDΓ : D ∈ Γ) (hD : realSLMobius D ≠ 1)
    (htD : 4 < (Matrix.trace D.val) ^ 2)
    (τ : Loop X) (hcov : Covers p D τ)
    (L : HalfPlaneLine) (hne : L ≠ hHyperbolicAxis D hD htD)
    (hcross : (L.carrier ∩ (hHyperbolicAxis D hD htD).carrier).Nonempty)
    (α : ℝ → ℍ) (hα : range α = L.carrier) :
    (∀ u : ℝ, (freeHomotopyLength q ⟨m τ.1, τ.2.map m.continuous⟩).toReal ≤
      dist (F (α u)) (F (D • α u))) ∧
    ∃ u : ℝ, (freeHomotopyLength q ⟨m τ.1, τ.2.map m.continuous⟩).toReal =
      dist (F (α u)) (F (D • α u)) := by
  obtain ⟨E, hEΔ, hDE⟩ := h23l_deck hp hq hF hDΓ
  have hmove : D • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
    intro he
    have hh := metricTranslationLength_le_displacement D UpperHalfPlane.I
    rw [he, dist_self] at hh
    exact not_lt_of_ge hh (hHyperbolic_translationLength_pos D hD htD)
  have hE1 : E ≠ 1 := by
    intro he
    have hh := hDE UpperHalfPlane.I
    rw [he, one_smul] at hh
    exact hmove (F.injective hh)
  have hEm1 : E ≠ -1 := by
    intro he
    have hh := hDE UpperHalfPlane.I
    rw [he, s27g_neg_one_smul] at hh
    exact hmove (F.injective hh)
  have hEhyp : IsHyperbolic E := cocompact_elements_hyperbolic
    (utm_x2_isFuchsian hq) (s27g_actsFreely hq) (utm_exists_compact_translate hq) E hEΔ hE1 hEm1
  have htE : 4 < (Matrix.trace E.val) ^ 2 := by
    have hh : 2 < |Matrix.trace E.val| := by
      simpa only [IsHyperbolic, slTrace, Matrix.trace_fin_two] using hEhyp
    nlinarith [sq_abs (Matrix.trace E.val)]
  have hE : realSLMobius E ≠ 1 := realSLMobius_ne_one_of_trace_sq_gt_four E htE
  have hEcovers := covering_lift_covers m F hF D E hDE τ hcov
  have hT : translationLength E = hTranslationLength (hSLIsometry E) := by
    change translationLength E = ⨅ z : ℍ, dist z (E • z)
    exact (translationLength_eq_inf_dist hEhyp).1
  have hlen : (freeHomotopyLength q ⟨m τ.1, τ.2.map m.continuous⟩).toReal =
      hTranslationLength (hSLIsometry E) := by
    rw [s30a_len_hyp hq hEΔ hEhyp hEcovers, hT,
      ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos E hE htE).le]
  refine ⟨?_, ?_⟩
  · intro u
    rw [hlen, hDE]
    exact metricTranslationLength_le_displacement E (F (α u))
  · let J := (hHyperbolicAxis E hE htE).carrier
    have hJ : IsConnected J := by
      obtain ⟨β, hβ, hβrange⟩ := (hHyperbolicAxis E hE htE).exists_isometric_param
      rw [show J = range β from hβrange.symm]
      exact isConnected_range hβ.continuous
    have hJinv (z : ℍ) : E • z ∈ J ↔ z ∈ J := by
      have hi : (E • · : ℍ → ℍ) '' J = J := hHyperbolicAxis_invariant E hE htE
      constructor
      · intro hz
        have him : E • z ∈ (E • · : ℍ → ℍ) '' J := hi.symm ▸ hz
        obtain ⟨w, hw, he⟩ := him
        exact MulAction.injective E he ▸ hw
      · intro hz
        exact hi ▸ mem_image_of_mem (E • · : ℍ → ℍ) hz
    let K := F.symm '' J
    have hK : IsConnected K := hJ.image F.symm F.symm.continuous.continuousOn
    have hKmem (z : ℍ) : z ∈ K ↔ F z ∈ J := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa only [F.apply_symm_apply] using hw
      · intro hz
        exact ⟨F z, hz, F.symm_apply_apply z⟩
    have hKinv (z : ℍ) : D • z ∈ K ↔ z ∈ K := by
      rw [hKmem, hKmem, hDE, hJinv]
    obtain ⟨z, hzK, hzL⟩ := connected_invariant_inter_of_hyperbolic_axis_crossing
      D hD htD L hne hcross K hK hKinv
    obtain ⟨u, rfl⟩ := hα.symm ▸ hzL
    refine ⟨u, ?_⟩
    rw [hlen, hDE]
    exact ((hHyperbolic_translation_minimum E hE htE (F (α u))).mpr ((hKmem _).mp hzK)).symm

end LowDimensionalTopology.Geometry.Teichmuller
