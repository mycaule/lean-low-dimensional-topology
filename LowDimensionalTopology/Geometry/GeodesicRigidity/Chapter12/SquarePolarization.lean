module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.AffineCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.QuadraticFractionCover
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor

public section

open Set Polynomial
open scoped MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private theorem exists_translation_identity {ι : Type*} [Countable ι]
    (B : ℝ →+ ℝ) (hB : Function.Injective B) (N Q : ι → ℝ[X])
    (hhit : ∀ x : ℝ, ∃ i, (N i).eval (B x) = B (x * (x + 1)) * (Q i).eval (B x))
    (a : ℝ) (E : ℝ →+ ℝ) (hE : (range E).Countable)
    (he : ∀ x : ℝ, B (a * x) = a * B x + E x) :
    ∃ i j b, taylor (B a) (N i) * Q j - N j * taylor (B a) (Q i) =
      (C (2 * a) * X + C b) * (taylor (B a) (Q i) * Q j) := by
  let : Countable (range E) := hE.to_subtype
  let left (i j : ι) := taylor (B a) (N i) * Q j - N j * taylor (B a) (Q i)
  let right (i j : ι) (d : ℝ) :=
    (C (2 * a) * X + C (B (a * (a + 1)) + 2 * d)) * (taylor (B a) (Q i) * Q j)
  let hits (k : ι × ι × range E) : Set ℝ :=
    {y | (left k.1 k.2.1).eval y = (right k.1 k.2.1 k.2.2).eval y}
  have hpolar (x : ℝ) : B ((x + a) * (x + a + 1)) - B (x * (x + 1)) =
      2 * a * B x + (B (a * (a + 1)) + 2 * E x) := by
    have h : (x + a) * (x + a + 1) = x * (x + 1) + a * (a + 1) + (a * x + a * x) := by
      ring
    simp only [h, map_add]
    linear_combination 2 * he x
  have hsubset : range B ⊆ ⋃ k, hits k := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hhit (x + a)
    obtain ⟨j, hj⟩ := hhit x
    rw [map_add] at hi
    refine mem_iUnion.mpr ⟨(i, j, ⟨E x, mem_range_self (f := E) x⟩), ?_⟩
    change (left i j).eval (B x) = (right i j (E x)).eval (B x)
    simp only [left, right, eval_add, eval_sub, eval_mul, eval_C, eval_X, taylor_eval, hi, hj]
    linear_combination ((Q i).eval (B x + B a) * (Q j).eval (B x)) * hpolar x
  have hunc : ¬ (range B).Countable := by
    intro h
    apply Set.not_countable_univ (α := ℝ)
    simpa only [Set.preimage_range] using h.preimage hB
  obtain ⟨k, hk⟩ := exists_not_countable_inter_of_subset_iUnion hunc hsubset
  have hinf : (range B ∩ hits k).Infinite := fun h ↦ hk h.countable
  refine ⟨k.1, k.2.1, B (a * (a + 1)) + 2 * (k.2.2 : ℝ), ?_⟩
  exact eq_of_infinite_eval_eq (left k.1 k.2.1) (right k.1 k.2.1 k.2.2)
    (Set.Infinite.mono inter_subset_right hinf)

private theorem polynomial_parts_of_translation {p q r d L : ℝ[X]} (u : ℝ)
    (hq : q ≠ 0) (hd : d ≠ 0)
    (h : taylor u p * d - r * taylor u q = L * (taylor u q * d)) :
    taylor u (p / q) - r / d = L := by
  let R := taylor u (p % q) * d - r % d * taylor u q
  let H := taylor u q * d
  let Z := L - (taylor u (p / q) - r / d)
  have h₁ := congrArg (taylor u) (EuclideanDomain.div_add_mod p q)
  rw [map_add, taylor_mul] at h₁
  have hprod : R = H * Z := by
    rw [← h₁, ← EuclideanDomain.div_add_mod r d] at h
    dsimp only [R, H, Z]
    linear_combination h
  have hlt : R.degree < H.degree := by
    dsimp only [R, H]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · simp only [degree_mul, degree_taylor]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hd) (degree_mod_lt p hq)
    · rw [mul_comm (r % d) _, degree_mul, degree_mul]
      simpa only [degree_taylor] using
        WithBot.add_lt_add_left (degree_ne_bot.mpr hq) (degree_mod_lt r hd)
  have ht : taylor u q ≠ 0 := fun he ↦ hq ((taylor_eq_zero u q).mp he)
  have hzero : Z = 0 := by
    by_contra hn
    have hR : R ≠ 0 := hprod.trans_ne (mul_ne_zero (mul_ne_zero ht hd) hn)
    exact (not_le_of_gt hlt) (degree_le_of_dvd ⟨Z, hprod⟩ hR)
  exact (sub_eq_zero.mp hzero).symm

private theorem centered_difference (p : ℝ[X]) (hp : p.natDegree ≤ 2) (v : ℝ) :
    p.eval (1 + v) - p.eval (-1 + v) = 4 * p.coeff 2 * v + 2 * p.coeff 1 := by
  have h := p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have hval (z : ℝ) : p.eval z = p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 := by
    simpa [Finset.sum_range_succ] using congrArg (fun q : ℝ[X] ↦ q.eval z) h
  simp only [hval]
  ring

private theorem linear_slope_of_polynomial_parts {P R : ℝ[X]} (hP : P.natDegree ≤ 2)
    (hR : R.natDegree ≤ 2) {u a b : ℝ} (h : taylor u P - R = C (2 * a) * X + C b) :
    a = P.coeff 2 * u + (P.coeff 1 - R.coeff 1) / 2 := by
  have heval (z : ℝ) : P.eval (z + u) - R.eval z = 2 * a * z + b := by
    simpa only [eval_sub, taylor_eval, eval_add, eval_mul, eval_C, eval_X] using
      congrArg (fun q : ℝ[X] ↦ q.eval z) h
  have hr : R.eval 1 - R.eval (-1) = 2 * R.coeff 1 := by
    simpa only [add_zero, mul_zero, zero_add] using centered_difference R hR 0
  linarith only [heval 1, heval (-1), centered_difference P hP u, hr]

theorem exists_uniform_additive_error_of_square_polarization (B : ℝ →+ ℝ)
    (hB : Function.Injective B)
    (hscalar : ∀ a : ℝ, ∃ E : ℝ →+ ℝ, (range E).Countable ∧
      ∀ x : ℝ, B (a * x) = a * B x + E x)
    (M : ℕ → PGL(2, ℝ)) (hM : ∀ z : range (OnePoint.map B),
      ∃ i, M i • z.1 = (transportedInversion B hB z).1) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ E : ℝ →+ ℝ, (range E).Countable ∧ ∀ x : ℝ, B x = c * x + E x := by
  classical
  obtain ⟨F, hF, hdeg, hhit⟩ := exists_quadratic_fraction_cover_of_inversion B hB M hM
  let : Countable F := hF.to_subtype
  let N (i : F) := i.1.1
  let Q (i : F) := i.1.2
  let P (i : F) := N i / Q i
  have hP (i : F) : (P i).natDegree ≤ 2 :=
    (natDegree_le_natDegree (degree_div_le (N i) (Q i))).trans (hdeg i.1 i.2).1
  have hN (x : ℝ) : ∃ i : F, (N i).eval (B x) = B (x * (x + 1)) * (Q i).eval (B x) := by
    obtain ⟨p, hp, _, hv⟩ := hhit x
    exact ⟨⟨p, hp⟩, hv⟩
  let p (k : F × F) := (P k.1).coeff 2
  let b (k : F × F) := ((P k.1).coeff 1 - (P k.2).coeff 1) / 2
  have hs (a : ℝ) : ∃ k : F × F, a = p k * B a + b k := by
    obtain ⟨E, hE, he⟩ := hscalar a
    obtain ⟨i, j, d, hid⟩ := exists_translation_identity B hB N Q hN a E hE he
    have hh := polynomial_parts_of_translation (B a) (hdeg i.1 i.2).2.2 (hdeg j.1 j.2).2.2 hid
    exact ⟨(i, j), linear_slope_of_polynomial_parts (hP i) (hP j) hh⟩
  let slope (k : F × F) := if p k = 0 then 1 else (p k)⁻¹
  let intercept (k : F × F) := if p k = 0 then B (b k) - b k else -(b k / p k)
  have hne (k : F × F) : slope k ≠ 0 := by
    by_cases hk : p k = 0 <;> simp [slope, hk]
  have hcover (a : ℝ) : ∃ k, B a = slope k * a + intercept k := by
    obtain ⟨k, hk⟩ := hs a
    refine ⟨k, ?_⟩
    by_cases hp : p k = 0
    · have heq : a = b k := by simpa only [hp, zero_mul, zero_add] using hk
      simp only [slope, intercept, ite_eq_left hp, one_mul, heq]
      ring
    · simp only [slope, intercept, ite_eq_right hp]
      calc
        B a = (a - b k) / p k := (eq_div_iff hp).mpr (by linear_combination -hk)
        _ = _ := by
          simp only [div_eq_mul_inv]
          ring
  obtain ⟨c, hc, hcount⟩ :=
    exists_countable_range_sub_mul_of_countable_affine_cover B slope intercept hne hcover
  refine ⟨c, hc, B - AddMonoidHom.mulLeft c, hcount, fun x ↦ ?_⟩
  change B x = c * x + (B x - c * x)
  ring

open Filter Topology in
theorem exists_uniform_additive_error_of_local_projective_conjugacy (B : ℝ →+ ℝ)
    (hB : Function.Injective B) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (hconj : ∀ᶠ g : GL (Fin 2) ℝ in 𝓝 1, ∃ M : ℕ → PGL(2, ℝ),
      ∀ x ∈ J, ∀ y : ℝ, g • (x : OnePoint ℝ) = (y : OnePoint ℝ) →
        ∃ n, M n • (B x : OnePoint ℝ) = (B y : OnePoint ℝ)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ E : ℝ →+ ℝ, (range E).Countable ∧ ∀ x : ℝ, B x = c * x + E x := by
  obtain ⟨M, hM⟩ := exists_global_inversion_cover_of_local_projective_conjugacy B hB hJ hne hconj
  exact exists_uniform_additive_error_of_square_polarization B hB
    (exists_additive_scalar_error_of_local_projective_conjugacy B hB hJ hne hconj) M hM

end LowDimensionalTopology.Geometry.GeodesicRigidity
