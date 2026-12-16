module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerKoszulOperator
public import Mathlib.Tactic.Abel

/-!
# Naturality of the original real Koszul curvature

The connection transformation is proved from the actual metric pullback.
Differentiating that identity and using symmetry of the genuine second and
third derivatives cancels the coordinate terms in the curvature commutator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract

local instance {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n)

local instance {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n)

local instance {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] E n)

local instance {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n) (𝕜' := ℝ)

local instance {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n) (𝕜' := ℝ)

local instance {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] E n) (𝕜' := ℝ)

private theorem fderiv_bilinear_const {n : ℕ}
    (B : E n → E n →L[ℝ] E n →L[ℝ] E n) (x : E n)
    (hB : DifferentiableAt ℝ B x) (u v w : E n) :
    fderiv ℝ (fun t => B t v w) x u = fderiv ℝ B x u v w := by
  have hd := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] using
    congrArg (fun L : E n →L[ℝ] E n => L u) hd.fderiv

private theorem connection_curvature_map {n : ℕ}
    (B C : E n → E n →L[ℝ] E n →L[ℝ] E n) (f : E n → E n) (x : E n)
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C (f x))
    (hf : ContDiffAt ℝ ∞ f x)
    (hconn : ∀ᶠ t in 𝓝 x, ∀ a b,
      fderiv ℝ f t (B t a b) = fderiv ℝ (fderiv ℝ f) t a b +
        C (f t) (fderiv ℝ f t a) (fderiv ℝ f t b))
    (u v w : E n) :
    fderiv ℝ f x
        (fderiv ℝ B x u v w - fderiv ℝ B x v u w +
          B x u (B x v w) - B x v (B x u w)) =
      fderiv ℝ C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w) -
        fderiv ℝ C (f x) (fderiv ℝ f x v) (fderiv ℝ f x u) (fderiv ℝ f x w) +
        C (f x) (fderiv ℝ f x u) (C (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)) -
        C (f x) (fderiv ℝ f x v) (C (f x) (fderiv ℝ f x u) (fderiv ℝ f x w)) := by
  have hJc : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hJ := hJc.differentiableAt (by simp)
  have hF := (hJc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hsJ := hJc.isSymmSndFDerivAt (by simp)
  have h0 := hconn.self_of_nhds
  have hd (a b c : E n) :
      fderiv ℝ f x (fderiv ℝ B x a b c) +
        fderiv ℝ (fderiv ℝ f) x a (B x b c) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c +
        fderiv ℝ C (f x) (fderiv ℝ f x a) (fderiv ℝ f x b) (fderiv ℝ f x c) +
        C (f x) (fderiv ℝ (fderiv ℝ f) x a b) (fderiv ℝ f x c) +
        C (f x) (fderiv ℝ f x b) (fderiv ℝ (fderiv ℝ f) x a c) := by
    have he : (fun t => fderiv ℝ f t (B t b c)) =ᶠ[𝓝 x]
        (fun t => fderiv ℝ (fderiv ℝ f) t b c +
          C (f t) (fderiv ℝ f t b) (fderiv ℝ f t c)) :=
      hconn.mono fun t ht => ht b c
    have hleft := hJ.hasFDerivAt.clm_apply
      ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
        (hasFDerivAt_const c x))
    have hright := ((hF.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)).add
        (((hC.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).clm_apply
          (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const b x))).clm_apply
            (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const c x)))
    have hh := congrArg (fun L : E n →L[ℝ] E n => L a)
      (hleft.unique (hright.congr_of_eventuallyEq he))
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.flip_apply] at hh
    have hadd (p q r s : E n) : p + (q + (r + s)) = p + s + r + q := by abel
    exact hh.trans (hadd _ _ _ _)
  have hd' (a b c : E n) := eq_sub_of_add_eq (hd a b c)
  simp only [map_sub, map_add]
  rw [hd' u v w, hd' v u w, h0 u (B x v w), h0 v (B x u w), h0 v w, h0 u w]
  simp only [map_add]
  rw [hs v u]
  have hthird : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w :=
    congrArg (fun L : E n →L[ℝ] E n => L w) (hsJ u v)
  rw [hthird]
  abel

/-- Naturality for the exact real curvature defined in the original
contract. Every hypothesis is local smooth metric data, an actual metric
pullback, or invertibility of the coordinate differential. -/
theorem realCurvature_map {n : ℕ} (H K : Coeff n) (f : E n → E n)
    (s t : Set (E n)) (hs : IsOpen s) (ht : IsOpen t)
    (hH : ContDiffOn ℝ ∞ H s) (hK : ContDiffOn ℝ ∞ K t)
    (huH : ∀ x ∈ s, IsUnit (H x)) (huK : ∀ y ∈ t, IsUnit (K y))
    (hKs : ∀ y ∈ t, (K y).IsHermitian)
    (hf : ContDiffOn ℝ ∞ f s) (hft : MapsTo f s t)
    (hpull : ∀ x ∈ s, ∀ a b,
      metric H x a b = metric K (f x) (fderiv ℝ f x a) (fderiv ℝ f x b))
    (hJ : ∀ x ∈ s, Function.Surjective (fderiv ℝ f x))
    (x : E n) (hx : x ∈ s) (u v w : E n) :
    fderiv ℝ f x (realCurvature H x u v w) =
      realCurvature K (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have hgm := contDiffOn_metricOperator H s hH
  have hgn := contDiffOn_metricOperator K t hK
  have hDgm (z : E n) (hz : z ∈ s) : DifferentiableAt ℝ (metricOperator H) z :=
    (hgm.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hDgn (z : E n) (hz : z ∈ t) : DifferentiableAt ℝ (metricOperator K) z :=
    (hgn.contDiffAt (ht.mem_nhds hz)).differentiableAt (by simp)
  have hB := contDiffOn_koszulOperator H s hs hH huH
  have hC := contDiffOn_koszulOperator K t ht hK huK
  have hB0 (z : E n) (hz : z ∈ s) (a b : E n) :
      koszulOperator H z a b = koszul H z a b := koszulOperator_apply H z (hDgm z hz) a b
  have hC0 (z : E n) (hz : z ∈ t) (a b : E n) :
      koszulOperator K z a b = koszul K z a b := koszulOperator_apply K z (hDgn z hz) a b
  have hDB (a b c : E n) : fderiv ℝ (koszulOperator H) x a b c =
      fderiv ℝ (fun z => koszul H z b c) x a := by
    rw [← fderiv_bilinear_const _ x
      ((hB.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)) a b c]
    have he : (fun z => koszulOperator H z b c) =ᶠ[𝓝 x] (fun z => koszul H z b c) := by
      filter_upwards [hs.mem_nhds hx] with z hz
      exact hB0 z hz b c
    exact congrArg (fun L : E n →L[ℝ] E n => L a) (he.fderiv_eq (𝕜 := ℝ))
  have hDC (a b c : E n) : fderiv ℝ (koszulOperator K) (f x) a b c =
      fderiv ℝ (fun z => koszul K z b c) (f x) a := by
    rw [← fderiv_bilinear_const _ (f x)
      ((hC.contDiffAt (ht.mem_nhds (hft hx))).differentiableAt (by simp)) a b c]
    have he : (fun z => koszulOperator K z b c) =ᶠ[𝓝 (f x)] (fun z => koszul K z b c) := by
      filter_upwards [ht.mem_nhds (hft hx)] with z hz
      exact hC0 z hz b c
    exact congrArg (fun L : E n →L[ℝ] E n => L a) (he.fderiv_eq (𝕜 := ℝ))
  have hconn : ∀ᶠ z in 𝓝 x, ∀ a b,
      fderiv ℝ f z (koszulOperator H z a b) = fderiv ℝ (fderiv ℝ f) z a b +
        koszulOperator K (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) := by
    filter_upwards [hs.mem_nhds hx] with z hz
    intro a b
    rw [hB0 z hz, hC0 (f z) (hft hz)]
    apply koszul_map H K f z (huH z hz) (huK (f z) (hft hz))
      (hDgm z hz) (hDgn (f z) (hft hz)) (hKs (f z) (hft hz))
      (hf.contDiffAt (hs.mem_nhds hz)) _ (hJ z hz) a b
    filter_upwards [hs.mem_nhds hz] with z' hz'
    exact hpull z' hz'
  have hc := connection_curvature_map (koszulOperator H) (koszulOperator K) f x
    ((hB.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp))
    ((hC.contDiffAt (ht.mem_nhds (hft hx))).differentiableAt (by simp))
    (hf.contDiffAt (hs.mem_nhds hx)) hconn u v w
  simpa only [realCurvature, hDB, hDC, hB0 x hx, hC0 (f x) (hft hx)] using hc

end LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract
