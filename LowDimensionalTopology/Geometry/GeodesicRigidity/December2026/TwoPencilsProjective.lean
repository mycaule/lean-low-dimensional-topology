module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.TwoPencilsCoordinates

/-! # The projective alternative when the two pole forms are dependent -/

@[expose] public section
noncomputable section

open Set Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Envelope Collapse

theorem forms_dependent {p r : PencilForm} (hp : p ≠ 0)
    (h : formColumn p ⨯₃ formColumn r = 0) : ∃ t : ℝ, r = t • p := by
  have hn : ¬ LinearIndependent ℝ ![formColumn p,formColumn r] := by
    intro hi
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr hi) h
  rw [LinearIndependent.pair_iff' (formColumn_ne hp), not_forall_not] at hn
  obtain ⟨t, ht⟩ := hn
  refine ⟨t, LinearMap.ext fun x => ?_⟩
  change r x = t * p x
  rw [← formColumn_apply r, ← ht, smul_dotProduct, formColumn_apply, smul_eq_mul]

theorem projective_of_dependent {N M : Column →ₗ[ℝ] Column} (F : PencilNormalForm N M)
    (hp : F.p ≠ 0) (hr : F.r ≠ 0)
    (hcommon : ∀ x, N x = 0 → M x = 0 → x = 0)
    (hdep : formColumn F.p ⨯₃ formColumn F.r = 0) :
    ∃ P : Matrix3, ∀ x y : Point,
      Proportional (N (lift x) ⨯₃ M (lift x)) (lift y) → ActsAt P x y := by
  obtain ⟨t, ht⟩ := forms_dependent hp hdep
  have ht0 : t ≠ 0 := by
    intro h
    exact hr (ht.trans (by rw [h, zero_smul]))
  let J : Column →ₗ[ℝ] Column := LinearMap.pi ![F.s,t • F.q,(-t) • F.p]
  have hj (x : Column) : J x = ![F.s x,t*F.q x,-t*F.p x] := by
    ext i
    fin_cases i <;> simp [J,smul_eq_mul]
  have hi : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hs : F.s x = 0 := congrFun hx 0
    have hq : F.q x = 0 := by
      have h : t * F.q x = 0 := congrFun hx 1
      exact (mul_eq_zero.mp h).resolve_left ht0
    have hp' : F.p x = 0 := by
      have h : -t * F.p x = 0 := congrFun hx 2
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr ht0)
    apply hcommon x
    · exact (F.kernel_left x).mp ⟨hp',hq⟩
    · apply (F.kernel_right x).mp
      exact ⟨by simp [ht,hp'],hs⟩
  let K := LinearMap.toMatrix' J
  have hK : Function.Injective K.mulVec := by
    intro x y h
    apply hi
    simpa only [K, LinearMap.toMatrix'_mulVec] using h
  have hu : IsUnit K := Matrix.mulVec_injective_iff_isUnit.mp hK
  let G : Matrix3 := hu.unit
  have hg (x : Column) : G.val.mulVec x = J x := by
    change hu.unit.val.mulVec x = J x
    rw [hu.unit_spec]
    exact LinearMap.toMatrix'_mulVec J x
  have factor (x : Column) : pencilQuadratic F.p F.q F.r F.s x = F.p x • J x := by
    rw [hj]
    ext i
    fin_cases i <;> simp [pencilQuadratic,ht,smul_eq_mul]
    ring
  refine ⟨F.target * G, fun x y h => ?_⟩
  obtain ⟨k,hk,hR⟩ := h
  have he : F.p (lift x) • (F.target * G).val.mulVec (lift x) =
      (F.factor*k) • lift y := by
    rw [column_mul,hg,← Matrix.mulVec_smul,← factor,F.identity,hR,smul_smul]
  have hpx : F.p (lift x) ≠ 0 := by
    intro h
    have hz := congrFun he 2
    change F.p (lift x) * _ = (F.factor*k)*1 at hz
    rw [h,zero_mul,mul_one] at hz
    exact (mul_ne_zero F.factor_ne hk) hz.symm
  refine ⟨(F.p (lift x))⁻¹ * (F.factor*k),
    mul_ne_zero (inv_ne_zero hpx) (mul_ne_zero F.factor_ne hk),?_⟩
  have hz := congrArg (fun z : Column => (F.p (lift x))⁻¹ • z) he
  simpa only [smul_smul,inv_mul_cancel₀ hpx,one_smul] using hz

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
