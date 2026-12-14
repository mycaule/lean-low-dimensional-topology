module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.CommonPencilDefect
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.GenericDefect
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAdditiveRigidity
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalTorusExclusion
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.PencilCoordinateLaws

/-! # The common parameter is affine modulo countably many translations

The three normal forms have the same readouts as in Chapter 13.
Here both tori are eliminated by consecutive powers. The additive case
uses the analytic cover of the transported inversion.
-/

public section
noncomputable section

open Set
open scoped MatrixGroups Topology IsMulCommutative

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

variable {F ι : Type*} [Field F] [Algebra F ℝ] [CharZero F] [Countable F]
variable {X Y : ι → PencilMatrix F} {h : ℝ → ℝ} {ε : ℝ} {B : CommonPencilBase X Y h ε}

omit [Countable F] in
private abbrev readout (T : CommonPencilCoordinates B) : B.rightGroup →* PGL(2, ℝ) :=
  conjugateReadout (Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (algebraMap F ℝ) T.normal.basis)) B.rightGroup

omit [Countable F] in
private theorem readout_value (T : CommonPencilCoordinates B) (t : B.domain) :
    readout T (T.value t) = T.normal.kind.value (T.parameter t) (T.valid t) := by
  let Q := Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap F ℝ) T.normal.basis)
  let v := T.normal.kind.value (T.parameter t) (T.valid t)
  change Q⁻¹ * (T.value t : PGL(2, ℝ)) * (Q⁻¹)⁻¹ = v
  rw [T.coe_value t]
  change Q⁻¹ * (Q * v * Q⁻¹) * (Q⁻¹)⁻¹ = v
  group

theorem affine_common_parameter (T : CommonPencilCoordinates B)
    (hfib : ∀ z, (T.parameter ⁻¹' {z}).Countable)
    (hcon : LocalProjectiveConjugacy T.parameter)
    (hrow : ∀ a : B.domain, (a : ℝ) ∉ B.exceptions → ∃ N : Set ℝ, N.Countable ∧
      ∀ (b : B.domain) (h : (a : ℝ) + b ∈ B.domain), (b : ℝ) ∉ N →
        T.value ⟨(a : ℝ) + b, h⟩ * (T.value a)⁻¹ * (T.value b)⁻¹ ∈ B.coefficientSubgroup) :
    ∃ r > 0, ∃ hrV : Ioo (-r) r ⊆ B.domain, ∃ c : ℝ, c ≠ 0 ∧ ∃ D : Set ℝ, D.Countable ∧
      ∀ t : Ioo (-r) r, ∃ d ∈ D, T.parameter ⟨t, hrV t.2⟩ = ((c * t + d : ℝ) : OnePoint ℝ) := by
  let : IsMulCommutative B.rightGroup := B.rightGroup_commutative
  let E : Set B.domain := Subtype.val ⁻¹' B.exceptions
  have hE : E.Countable := B.exceptions_countable.preimage Subtype.val_injective
  have hV : B.domain ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr B.radius_pos) B.radius_pos
  obtain ⟨r, hr, hrV, D, _, hD, hfull⟩ := generic_defect_to_full_local_defect hV T.value
    B.coefficientSubgroup B.coefficientSubgroup_countable hE hrow
  let K := Ioo (-r) r
  let j := Set.inclusion hrV
  let k (t : K) := T.parameter (j t)
  let α (t : K) := T.value (j t)
  have hkfib (z : OnePoint ℝ) : (k ⁻¹' {z}).Countable :=
    (hfib z).preimage (Set.inclusion_injective hrV)
  have hl : LocalProjectiveConjugacy k := hcon.restrict hrV
  have hK : K ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hr) hr
  have hα (x y : K) (hxy : (x : ℝ) + y ∈ K) :
      α ⟨(x : ℝ) + y, hxy⟩ * (α x)⁻¹ * (α y)⁻¹ ∈ D :=
    hfull (j x) (j y) (hrV hxy) x.2 y.2 hxy
  cases hk : T.normal.kind with
  | additive =>
    have hv (t : K) : PencilGroupKind.additive.Valid (k t) := hk ▸ T.valid (j t)
    let β (t : K) := finitePencilParameter (k t) (valid_parameter_finite (hv t) (by decide))
    have hb (t : K) : (β t : OnePoint ℝ) = k t := coe_finitePencilParameter _ _
    have hf (x : ℝ) : (β ⁻¹' {x}).Countable := (hkfib (x : OnePoint ℝ)).mono fun t ht ↦
      (hb t).symm.trans (congrArg ((↑) : ℝ → OnePoint ℝ) (show β t = x from ht))
    let η (t : K) := Multiplicative.ofAdd (β t)
    have he (t : K) : additiveParameterHom (η t) = readout T (α t) := by
      rw [show readout T (α t) = PencilGroupKind.additive.value (k t) (hv t) by
        simpa only [hk] using readout_value T (j t)]
      exact (additive_value_read _ _).symm
    have hm := countable_defects_of_readout η α additiveParameterHom additiveParameterHom_injective
      (readout T) he hD hα
    have hd : (localAdditiveDefects β).Countable := by
      apply (hm.image Multiplicative.toAdd).mono
      rintro _ ⟨x, y, hxy, rfl⟩
      refine ⟨η ⟨(x : ℝ) + y, hxy⟩ / (η x * η y), ⟨x, y, hxy, rfl⟩, ?_⟩
      change β ⟨(x : ℝ) + y, hxy⟩ - (β x + β y) = _
      abel
    have hβ : LocalProjectiveConjugacy (fun t ↦ (β t : OnePoint ℝ)) := by
      simpa only [hb] using hl
    obtain ⟨s, hs, hsK, c, hc, W, hW, hw⟩ := local_countable_additive_defect_rigidity hK β hf hd hβ
    refine ⟨s, hs, hsK.trans hrV, c, hc, W, hW, fun t ↦ ?_⟩
    let x : K := ⟨t, hsK t.2⟩
    refine ⟨β x - c * t, hw x t.2, ?_⟩
    change k x = _
    rw [← hb]
    apply congrArg ((↑) : ℝ → OnePoint ℝ)
    ring
  | split =>
    have hv (t : K) : PencilGroupKind.split.Valid (k t) := hk ▸ T.valid (j t)
    let η (t : K) := splitParameter (k t) (hv t)
    have hb (t : K) : ((η t : ℝ) : OnePoint ℝ) = k t := coe_splitParameter _ _
    have hf (z : ℝˣ) : (η ⁻¹' {z}).Countable := (hkfib ((z : ℝ) : OnePoint ℝ)).mono fun t ht ↦
      (hb t).symm.trans (congrArg (fun v : ℝˣ ↦ ((v : ℝ) : OnePoint ℝ)) ht)
    have he (t : K) : scalingParameterHom (η t) = readout T (α t) := by
      rw [show readout T (α t) = PencilGroupKind.split.value (k t) (hv t) by
        simpa only [hk] using readout_value T (j t)]
      exact (split_value_read _ _).symm
    have hdef := countable_defects_of_readout η α scalingParameterHom scalingParameterHom_injective
      (readout T) he hD hα
    exact (exclude_split hK η hf hdef (by simpa only [hb] using hl)).elim
  | circular =>
    let η (t : K) := circleCayley (k t)
    have hf (z : Circle) : (η ⁻¹' {z}).Countable := (hkfib (circleCayleyEquiv.symm z)).mono
      fun t ht ↦ circleCayleyEquiv.injective ((show η t = z from ht).trans
        (circleCayleyEquiv.apply_symm_apply _).symm)
    let φ := scalingParameterHom.comp Circle.toUnits
    have hin : Function.Injective φ := scalingParameterHom_injective.comp
      (fun _ _ hh ↦ Circle.ext (congrArg (Units.val : ℂˣ → ℂ) hh))
    let ψ := (MulAut.conj circleEigenbasis).toMonoidHom.comp
      ((Matrix.ProjGenLinGroup.map Complex.ofRealHom).comp (readout T))
    have he (t : K) : φ (η t) = ψ (α t) := by
      have hv : PencilGroupKind.circular.Valid (k t) := hk ▸ T.valid (j t)
      change _ = circleEigenbasis * Matrix.ProjGenLinGroup.map Complex.ofRealHom
        (readout T (α t)) * circleEigenbasis⁻¹
      rw [show readout T (α t) = PencilGroupKind.circular.value (k t) hv by
        simpa only [hk] using readout_value T (j t)]
      exact (circle_value_read _ _).symm
    have hdef := countable_defects_of_readout η α φ hin ψ he hD hα
    apply (exclude_circle hK η hf hdef ?_).elim
    change LocalProjectiveConjugacy (fun t ↦ circleCayleyEquiv.symm (circleCayleyEquiv (k t)))
    simpa only [Equiv.symm_apply_apply] using hl

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
