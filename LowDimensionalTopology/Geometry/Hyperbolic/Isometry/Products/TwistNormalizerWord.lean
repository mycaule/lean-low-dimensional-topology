/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.TwistTraceLengthAsymptotics
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.TwistTransitionEndpoints
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Group

/-! The length slope of an actual ordered word of oriented axis translations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Mobius

/-- The original ordered holonomy word: oriented translations along the
specified axes, followed by the original full-period matrix. -/
def conjugatedTwistWord (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  (Qs.map fun Q => Q * hLogDilationSL (t / 2) * Q⁻¹).prod * B

/-- Transitions between consecutive oriented axis frames, ending at the
specified closing frame. -/
def normalizerTransitions (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    List (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  match Qs with
  | [] => [Q⁻¹ * C]
  | R :: Rs => Q⁻¹ * R :: normalizerTransitions R Rs C

@[simp] theorem normalizerTransitions_length
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (normalizerTransitions Q Qs C).length = Qs.length + 1 := by
  induction Qs generalizing Q with
  | nil => rfl
  | cons R Rs ih => simp only [normalizerTransitions, List.length_cons, ih]

theorem normalizerTransitions_ne_nil
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) : normalizerTransitions Q Qs C ≠ [] := by
  cases Qs <;> simp [normalizerTransitions]

private theorem normalizerTransitions_product
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (C D : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ((normalizerTransitions Q Qs C).map fun E => D * E).prod =
      Q⁻¹ * ((Q :: Qs).map fun R => R * D * R⁻¹).prod * C := by
  induction Qs generalizing Q with
  | nil => simp only [normalizerTransitions, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; group
  | cons R Rs ih =>
    change (D * (Q⁻¹ * R)) * ((normalizerTransitions R Rs C).map fun E => D * E).prod =
      Q⁻¹ * ((Q * D * Q⁻¹) * ((R :: Rs).map fun S => S * D * S⁻¹).prod) * C
    rw [ih]
    group

/-- The transition word is conjugate to the original axis-translation word
by the actual first oriented frame. -/
theorem diagonalTwistWord_normalizerTransitions
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    diagonalTwistWord (normalizerTransitions Q Qs (B * Q)) t =
      Q⁻¹ * conjugatedTwistWord (Q :: Qs) B t * Q := by
  simpa only [diagonalTwistWord, conjugatedTwistWord, mul_assoc] using
    normalizerTransitions_product Q Qs (B * Q) (hLogDilationSL (t / 2))

private theorem normalizerTransitions_entries_ne_zero
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (C : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hchain : (Q :: Qs ++ [C]).IsChain (fun U V => (U⁻¹ * V) 0 0 ≠ 0)) :
    ∀ E ∈ normalizerTransitions Q Qs C, E 0 0 ≠ 0 := by
  induction Qs generalizing Q with
  | nil =>
    intro E hE
    have he : E = Q⁻¹ * C := by simpa only [normalizerTransitions, List.mem_singleton] using hE
    rw [he]
    exact (List.isChain_cons_cons.mp hchain).1
  | cons R Rs ih =>
    intro E hE
    rcases List.mem_cons.mp hE with he | hE
    · rw [he]
      exact (List.isChain_cons_cons.mp hchain).1
    · exact ih R (List.isChain_cons_cons.mp hchain).2 E hE

/-- An ordered finite family of genuinely oriented axis translations has
length slope exactly its number of axes. The chain includes the actual
closing matrix, so the cyclic final interaction is required too. -/
theorem tendsto_conjugatedTwistWord_translationLength_div
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hchain : (Q :: Qs ++ [B * Q]).IsChain (fun U V => (U⁻¹ * V) 0 0 ≠ 0)) :
    Tendsto (fun t : ℝ => LiZhongQC.translationLength (conjugatedTwistWord (Q :: Qs) B t) / t)
      atTop (𝓝 ((Qs.length + 1 : ℕ) : ℝ)) := by
  have h := tendsto_diagonalTwistWord_translationLength_div
    (normalizerTransitions Q Qs (B * Q)) (normalizerTransitions_ne_nil _ _ _)
    (normalizerTransitions_entries_ne_zero Q Qs (B * Q) hchain)
  rw [normalizerTransitions_length] at h
  convert h using 1
  funext t
  rw [diagonalTwistWord_normalizerTransitions]
  have he : LiZhongQC.slTrace (Q⁻¹ * conjugatedTwistWord (Q :: Qs) B t * Q) =
      LiZhongQC.slTrace (conjugatedTwistWord (Q :: Qs) B t) := by
    simpa only [inv_inv] using LiZhongQC.slTrace_conj Q⁻¹ (conjugatedTwistWord (Q :: Qs) B t)
  simp only [LiZhongQC.translationLength, he]

/-- The same slope theorem expressed solely with the actual outgoing and
incoming ideal endpoints of consecutive oriented frames. -/
theorem tendsto_conjugatedTwistWord_translationLength_div_of_endpoints
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (Qs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hchain : (Q :: Qs ++ [B * Q]).IsChain (fun U V =>
      (realSLMobius V).val ∞ ≠ (realSLMobius U).val ((0 : ℂ) : ExtendedComplex))) :
    Tendsto (fun t : ℝ => LiZhongQC.translationLength (conjugatedTwistWord (Q :: Qs) B t) / t)
      atTop (𝓝 ((Qs.length + 1 : ℕ) : ℝ)) := by
  apply tendsto_conjugatedTwistWord_translationLength_div Q Qs B
  exact hchain.imp (fun _ _ h => (normalizer_transition_entry_ne_zero_iff _ _).mpr h)

end LowDimensionalTopology.Geometry.Hyperbolic
