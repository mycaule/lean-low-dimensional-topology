module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerPureCoordinateCancellation

/-!
# The mixed component formula for the original real curvature

The real derivative of the actual Koszul vector is computed from its proved
Christoffel formula on the open domain. The two Wirtinger slots account for
the whole real derivative; the pure slot cancels by differentiating the
inverse-matrix contraction. The remaining slot is exactly `mixed`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
open Geometry.Teichmuller.HolomorphicNormalCoordinates

theorem antiHolSlot_fderiv_eq_dbar {n : ℕ} (f : E n → ℂ) (l : Fin n) (x : E n) :
    antiHolSlot (fderiv ℝ f x) l = dbar f l x := by
  unfold antiHolSlot dbar
  rw [I_smul_basis]
  rfl

theorem fderiv_eq_wirtingerSum {n : ℕ} (f : E n → ℂ) (x u : E n) :
    fderiv ℝ f x u = ∑ l, (u l * dz f l x + conj (u l) * dbar f l x) := by
  simpa only [holSlot_fderiv_eq_dz, antiHolSlot_fderiv_eq_dbar] using
    realLinearMap_eq_wirtingerSum (fderiv ℝ f x) u

section Kahler

variable {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hpos : ∀ x ∈ domain, (H x).PosDef)
    (hclosed : ∀ x ∈ domain, ∀ u v w : E n,
      fderiv ℝ (fun t => omega H t v w) x u -
        fderiv ℝ (fun t => omega H t u w) x v +
        fderiv ℝ (fun t => omega H t u v) x w = 0)

include hopen hH hpos hclosed

/-- Smoothness of the original real Koszul vector follows from the proved
component formula, with no separate connection regularity premise. -/
theorem contDiffOn_koszul (u v : E n) :
    ContDiffOn ℝ ∞ (fun x => koszul H x u v) domain := by
  classical
  apply contDiffOn_pi.mpr
  intro j
  have hg (k l : Fin n) : ContDiffOn ℝ ∞ (fun x => gamma H x j k l) domain :=
    contDiffOn_gamma H domain hopen hH (fun x hx => (hpos x hx).isUnit) j k l
  have hs : ContDiffOn ℝ ∞
      (fun x => ∑ k, ∑ l, gamma H x j k l * v k * u l) domain :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ((hg k l).mul contDiffOn_const).mul contDiffOn_const
  exact hs.congr fun x hx =>
    koszul_eq_gamma_sum domain H hopen hH hpos hclosed x hx u v j

theorem fderiv_koszul_component (x : E n) (hx : x ∈ domain)
    (u v w : E n) (j : Fin n) :
    fderiv ℝ (fun t => koszul H t v w) x u j =
      ∑ k, ∑ l, ∑ m,
        (u m * dz (fun t => gamma H t j k l) m x +
          conj (u m) * dbar (fun t => gamma H t j k l) m x) * w k * v l := by
  classical
  have hg (k l : Fin n) : DifferentiableAt ℝ (fun t => gamma H t j k l) x :=
    ((contDiffOn_gamma H domain hopen hH (fun y hy => (hpos y hy).isUnit) j k l).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ (fun t => koszul H t v w) x :=
    ((contDiffOn_koszul domain H hopen hH hpos hclosed v w).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun t => koszul H t v w j) =ᶠ[𝓝 x]
      (fun t => ∑ k, ∑ l, gamma H t j k l * w k * v l) := by
    filter_upwards [hopen.mem_nhds hx] with t ht
    exact koszul_eq_gamma_sum domain H hopen hH hpos hclosed t ht v w j
  have hd : HasFDerivAt (fun t => ∑ k, ∑ l, gamma H t j k l * w k * v l)
      (∑ k, ∑ l, (v l) • ((w k) • fderiv ℝ (fun t => gamma H t j k l) x)) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        (((hg k l).hasFDerivAt.mul_const (w k)).mul_const (v l))
  calc
    _ = fderiv ℝ (fun t => koszul H t v w j) x u := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using
        (congrArg (fun L : E n →L[ℝ] ℂ => L u) (fderiv_apply hk j)).symm
    _ = fderiv ℝ (fun t => ∑ k, ∑ l, gamma H t j k l * w k * v l) x u :=
      congrArg (fun L : E n →L[ℝ] ℂ => L u) (he.fderiv_eq (𝕜 := ℝ))
    _ = ∑ k, ∑ l, (v l) * ((w k) * fderiv ℝ (fun t => gamma H t j k l) x u) := by
      simpa only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul] using
        congrArg (fun L : E n →L[ℝ] ℂ => L u) hd.fderiv
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [fderiv_eq_wirtingerSum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring

theorem koszul_comp_component (x : E n) (hx : x ∈ domain)
    (u v w : E n) (j : Fin n) :
    koszul H x u (koszul H x v w) j =
      ∑ k, ∑ l, ∑ m,
        (∑ a, gamma H x j a m * gamma H x a k l) * w k * v l * u m := by
  classical
  rw [koszul_eq_gamma_sum domain H hopen hH hpos hclosed x hx]
  simp_rw [koszul_eq_gamma_sum domain H hopen hH hpos hclosed x hx,
    Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ a, ∑ m, ∑ k, ∑ l,
        gamma H x j a m * (gamma H x a k l * w k * v l) * u m) =
        ∑ m, ∑ k, ∑ l, ∑ a,
          gamma H x j a m * (gamma H x a k l * w k * v l) * u m := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ l, ∑ m, ∑ a,
        gamma H x j a m * (gamma H x a k l * w k * v l) * u m := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- The real curvature defined from the real Koszul vector has exactly the
mixed components in the original classical finite-coordinate contract. -/
theorem realCurvature_eq_mixed (x : E n) (hx : x ∈ domain)
    (u v w : E n) (j : Fin n) :
    realCurvature H x u v w j = ∑ k, ∑ l, ∑ m,
      mixed H x j k l m * w k * (u l * conj (v m) - v l * conj (u m)) := by
  classical
  let P (a b : E n) : ℂ := ∑ k, ∑ l, ∑ m,
    dz (fun t => gamma H t j k l) m x * w k * b l * a m
  let A (a b : E n) : ℂ := ∑ k, ∑ l, ∑ m,
    dbar (fun t => gamma H t j k l) m x * w k * b l * conj (a m)
  let Q (a b : E n) : ℂ := ∑ k, ∑ l, ∑ m,
    (∑ c, gamma H x j c m * gamma H x c k l) * w k * b l * a m
  have hder (a b : E n) :
      fderiv ℝ (fun t => koszul H t b w) x a j = P a b + A a b := by
    rw [fderiv_koszul_component domain H hopen hH hpos hclosed x hx]
    calc
      _ = ∑ k, ∑ l, ∑ m,
          (dz (fun t => gamma H t j k l) m x * w k * b l * a m +
            dbar (fun t => gamma H t j k l) m x * w k * b l * conj (a m)) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, P, A]
  have hcomp (a b : E n) : koszul H x a (koszul H x b w) j = Q a b :=
    koszul_comp_component domain H hopen hH hpos hclosed x hx a b w j
  have hswap (C : Fin n → Fin n → Fin n → ℂ) :
      (∑ k, ∑ l, ∑ m, C k l m * w k * u l * v m) =
        ∑ k, ∑ l, ∑ m, C k m l * w k * v l * u m := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hpure : P u v - P v u + Q u v - Q v u = 0 := by
    dsimp only [P, Q]
    rw [hswap (fun k l m => dz (fun t => gamma H t j k l) m x),
      hswap (fun k l m => ∑ c, gamma H x j c m * gamma H x c k l)]
    calc
      _ = ∑ k, ∑ l, ∑ m,
          (dz (fun t => gamma H t j k l) m x -
            dz (fun t => gamma H t j k m) l x +
            (∑ c, gamma H x j c m * gamma H x c k l) -
            (∑ c, gamma H x j c l * gamma H x c k m)) * w k * v l * u m := by
        simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        apply Finset.sum_eq_zero
        intro l _
        apply Finset.sum_eq_zero
        intro m _
        rw [gamma_pureHolomorphic domain H hopen hH
          (fun y hy => (hpos y hy).isUnit) x hx j k l m]
        simp
  have hanti : A u v - A v u = ∑ k, ∑ l, ∑ m,
      mixed H x j k l m * w k * (u l * conj (v m) - v l * conj (u m)) := by
    dsimp only [A]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    unfold mixed
    ring
  change (fderiv ℝ (fun t => koszul H t v w) x u j -
      fderiv ℝ (fun t => koszul H t u w) x v j +
      koszul H x u (koszul H x v w) j -
      koszul H x v (koszul H x u w) j) = _
  rw [hder u v, hder v u, hcomp u v, hcomp v u, ← hanti]
  linear_combination hpure

end Kahler

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
