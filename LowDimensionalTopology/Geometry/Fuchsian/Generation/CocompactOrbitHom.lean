/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.Generation.CocompactOrbitSteps

/-! A map respecting all products in a fixed displacement ball extends
uniquely from the shorter generators. The comparison is a finite grid
argument with no choice of an infinite presentation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Fuchsian

open scoped UpperHalfPlane
open Filter Metric Hyperbolic

namespace CocompactOrbit

variable {G H : Type} [Group G] [Group H] {D : ℝ} (A : CocompactOrbit G D)

private def along (f : G → H) (c : ℕ → G) : ℕ → H
  | 0 => 1
  | n + 1 => along f c n * f ((c n)⁻¹ * c (n + 1))

private theorem grid_comparison (hD : 0 < D) (f : G → H) (h1 : f 1 = 1)
    (hm : ∀ a b, A.disp a ≤ 6 * D + 2 → A.disp b ≤ 6 * D + 2 →
      A.disp (a * b) ≤ 6 * D + 2 → f (a * b) = f a * f b)
    (c d : ℕ → G) (hc : c 0 = 1) (hd : d 0 = 1)
    (hu : ∀ i, A.disp ((c i)⁻¹ * c (i + 1)) ≤ 2 * D + 1)
    (hv : ∀ i, A.disp ((d i)⁻¹ * d (i + 1)) ≤ 2 * D + 1)
    (hw : ∀ i, A.disp ((c i)⁻¹ * d i) ≤ 4 * D + 1) (i : ℕ) :
    along f d i = along f c i * f ((c i)⁻¹ * d i) := by
  induction i with
  | zero => simp [along, hc, hd, h1]
  | succ i hi =>
    have h₁ := hu i
    have h₂ := hv i
    have h₃ := hw i
    have h₄ := hw (i + 1)
    have e : A.disp ((c i)⁻¹ * d (i + 1)) ≤ 6 * D + 2 := by
      have h := A.disp_mul_le ((c i)⁻¹ * d i) ((d i)⁻¹ * d (i + 1))
      rw [mul_assoc, mul_inv_cancel_left] at h
      linarith
    rw [along, along, hi, mul_assoc, mul_assoc,
      ← hm _ _ (by linarith : A.disp ((c i)⁻¹ * d i) ≤ 6 * D + 2)
        (by linarith) (by rwa [mul_assoc, mul_inv_cancel_left]),
      ← hm _ _ (by linarith : A.disp ((c i)⁻¹ * c (i + 1)) ≤ 6 * D + 2)
        (by linarith) (by rwa [mul_assoc, mul_inv_cancel_left]),
      mul_assoc, mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left]

private theorem eventually_mul_hom (a : G → ℕ → H)
    (h1 : ∀ n, a 1 n = 1) (f : G → H)
    (hstep : ∀ g s, A.disp s ≤ 2 * D + 1 →
      ∀ᶠ n : ℕ in atTop, a (g * s) n = a g n * f s) :
    ∃ F : G →* H, ∀ s, A.disp s ≤ 2 * D + 1 → F s = f s := by
  have hex (g : G) : ∃ y, ∀ᶠ n : ℕ in atTop, a g n = y := by
    induction g using A.short_induction with
    | h1 => exact ⟨1, Eventually.of_forall h1⟩
    | hstep g s hs ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y * f s, ?_⟩
      filter_upwards [hy, hstep g s hs] with n hn hh
      rw [hh, hn]
  choose F hF using hex
  have ho : F 1 = 1 := by
    obtain ⟨n, hn⟩ := (hF 1).exists
    exact hn.symm.trans (h1 n)
  have hh (g s : G) (hs : A.disp s ≤ 2 * D + 1) : F (g * s) = F g * f s := by
    obtain ⟨n, hn, hm, hk⟩ := ((hF (g * s)).and ((hF g).and (hstep g s hs))).exists
    rw [← hn, hk, hm]
  have hmul (g s : G) : F (g * s) = F g * F s := by
    induction s using A.short_induction with
    | h1 => rw [mul_one, ho, mul_one]
    | hstep b c hc ih => rw [← mul_assoc, hh _ _ hc, hh b c hc, ih, mul_assoc]
  refine ⟨⟨⟨F, ho⟩, hmul⟩, fun s hs => ?_⟩
  change F s = f s
  simpa only [one_mul, ho] using hh 1 s hs

/-- Only the product table up to displacement `6D + 2` is needed to
define a homomorphism on the generators of displacement at most `2D + 1`. -/
theorem extend_short_hom (hD : 0 < D) (f : G → H) (h1 : f 1 = 1)
    (hm : ∀ a b, A.disp a ≤ 6 * D + 2 → A.disp b ≤ 6 * D + 2 →
      A.disp (a * b) ≤ 6 * D + 2 → f (a * b) = f a * f b) :
    ∃ F : G →* H, ∀ s, A.disp s ≤ 2 * D + 1 → F s = f s := by
  obtain ⟨c, hs, he, hbase, hsmall, hsync⟩ := A.exists_chains
  apply A.eventually_mul_hom (fun g n => along f (c g n) (n + 1)) _ f
  · intro g s h
    filter_upwards [hsmall g, hsmall (g * s)] with n hg hk
    have e := A.grid_comparison hD f h1 hm (c g n) (c (g * s) n)
      (hs g n) (hs (g * s) n) hg hk (fun i => by
        have ht := hsync g (g * s) n i
        rw [inv_mul_cancel_left] at ht
        linarith) (n + 1)
    simpa only [he, inv_mul_cancel_left] using e
  · intro n
    suffices ∀ i, along f (c 1 n) i = 1 from this _
    intro i
    induction i with
    | zero => rfl
    | succ i hi => simp [along, hi, hbase, h1]

end CocompactOrbit

end LowDimensionalTopology.Geometry.Fuchsian
