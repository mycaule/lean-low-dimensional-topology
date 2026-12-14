module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.CommonPencilCoordinates
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.LocalAdditiveMobiusCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.CircleCayley
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.CharacterDefects

public section
noncomputable section

open Set
open scoped MatrixGroups OnePoint Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

def finitePencilParameter (z : OnePoint ℝ) (hz : z ≠ ∞) : ℝ :=
  (OnePoint.ne_infty_iff_exists.mp hz).choose

theorem coe_finitePencilParameter (z : OnePoint ℝ) (hz : z ≠ ∞) :
    (finitePencilParameter z hz : OnePoint ℝ) = z :=
  (OnePoint.ne_infty_iff_exists.mp hz).choose_spec

theorem valid_parameter_finite {k : PencilGroupKind} {z : OnePoint ℝ}
    (hz : k.Valid z) (hk : k ≠ .circular) : z ≠ ∞ := by
  rintro rfl
  exact hk ((k.valid_at_infty).mp hz)

def splitParameter (z : OnePoint ℝ) (hz : PencilGroupKind.split.Valid z) : ℝˣ := by
  let e := valid_parameter_finite hz (by decide)
  refine Units.mk0 (finitePencilParameter z e) ?_
  have hv : PencilGroupKind.split.Valid ((finitePencilParameter z e : ℝ) : OnePoint ℝ) :=
    (coe_finitePencilParameter z e).symm ▸ hz
  exact ((PencilGroupKind.split.valid_at_finite _).mp hv).resolve_left (by simp)

theorem coe_splitParameter (z : OnePoint ℝ) (hz : PencilGroupKind.split.Valid z) :
    ((splitParameter z hz : ℝ) : OnePoint ℝ) = z :=
  coe_finitePencilParameter z (valid_parameter_finite hz (by decide))

def additiveParameterHom : Multiplicative ℝ →* PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.mk.comp (Matrix.GeneralLinearGroup.upperRightHom (R := ℝ)).toMonoidHom

theorem additiveParameterHom_injective : Function.Injective additiveParameterHom := by
  intro x y he
  have h := congrArg (fun P : PGL(2, ℝ) ↦ P • ((0 : ℝ) : OnePoint ℝ)) he
  have atZero (t : Multiplicative ℝ) :
      additiveParameterHom t • ((0 : ℝ) : OnePoint ℝ) = (t.toAdd : OnePoint ℝ) := by
    change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.upperRightHom t.toAdd) •
      ((0 : ℝ) : OnePoint ℝ) = _
    rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.upperRightHom]
  exact Multiplicative.toAdd.injective
    (OnePoint.coe_injective ((atZero x).symm.trans (h.trans (atZero y))))

def scalingParameterHom {F : Type*} [Field F] : Fˣ →* PGL(2, F) where
  toFun z := projectivizeMatrix !![(z : F), 0; 0, 1] (by simp)
  map_one' := by
    apply congrArg Matrix.ProjGenLinGroup.mk
    exact Units.ext Matrix.one_fin_two.symm
  map_mul' x y := by
    change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _ * Matrix.ProjGenLinGroup.mk _
    rw [← map_mul]
    apply congrArg Matrix.ProjGenLinGroup.mk
    apply Units.ext
    change !![(↑(x * y) : F), 0; 0, 1] = !![(x : F), 0; 0, 1] * !![(y : F), 0; 0, 1]
    simp

theorem scalingParameterHom_injective {F : Type*} [Field F] [DecidableEq F] :
    Function.Injective (scalingParameterHom (F := F)) := by
  intro x y he
  have h := congrArg (fun P : PGL(2, F) ↦ P • ((1 : F) : OnePoint F)) he
  apply Units.ext
  simpa [scalingParameterHom, projectivizeMatrix, OnePoint.smul_some_eq_ite,
    Matrix.GeneralLinearGroup.mkOfDetNeZero] using h

theorem additive_value_read (z : OnePoint ℝ) (hz : PencilGroupKind.additive.Valid z) :
    PencilGroupKind.additive.value z hz =
      additiveParameterHom (Multiplicative.ofAdd
        (finitePencilParameter z (valid_parameter_finite hz (by decide)))) := by
  have he := coe_finitePencilParameter z (valid_parameter_finite hz (by decide))
  generalize finitePencilParameter z (valid_parameter_finite hz (by decide)) = x at *
  subst z
  apply congrArg Matrix.ProjGenLinGroup.mk
  exact Units.ext rfl

theorem split_value_read (z : OnePoint ℝ) (hz : PencilGroupKind.split.Valid z) :
    PencilGroupKind.split.value z hz = scalingParameterHom (splitParameter z hz) := by
  have he := coe_splitParameter z hz
  generalize splitParameter z hz = x at *
  subst z
  apply congrArg Matrix.ProjGenLinGroup.mk
  exact Units.ext rfl

private def eigenbasisMatrix : PencilMatrix ℂ := !![1, Complex.I; 1, -Complex.I]

def circleEigenbasis : PGL(2, ℂ) := projectivizeMatrix eigenbasisMatrix (by
  simp only [eigenbasisMatrix, Matrix.det_fin_two_of, one_mul, mul_one]
  intro he
  have him := congrArg Complex.im he
  norm_num at him)

private theorem circular_diagonalization (q d : ℝ) (A : GL (Fin 2) ℝ)
    (hA : (A : PencilMatrix ℝ) = PencilGroupKind.circular.matrix q d) (z : ℂˣ)
    (hd : (d : ℂ) - Complex.I * q ≠ 0)
    (hz : ((d : ℂ) - Complex.I * q) * (z : ℂ) = (d : ℂ) + Complex.I * q) :
    circleEigenbasis * Matrix.ProjGenLinGroup.map Complex.ofRealHom (Matrix.ProjGenLinGroup.mk A) *
      circleEigenbasis⁻¹ = scalingParameterHom z := by
  let v := (d : ℂ) - Complex.I * q
  let u := (d : ℂ) + Complex.I * q
  have hdiag : v • (!![(z : ℂ), 0; 0, 1] : PencilMatrix ℂ) = !![u, 0; 0, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v, u, hz]
  have he : !![u, 0; 0, v] * eigenbasisMatrix =
      eigenbasisMatrix * Complex.ofRealHom.mapMatrix (A : PencilMatrix ℝ) := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, u, eigenbasisMatrix, PencilGroupKind.matrix, Matrix.mul_apply, Fin.sum_univ_two,
        RingHom.mapMatrix_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  apply mul_inv_eq_iff_eq_mul.mpr
  symm
  change Matrix.ProjGenLinGroup.mk _ * Matrix.ProjGenLinGroup.mk _ =
    Matrix.ProjGenLinGroup.mk _ * Matrix.ProjGenLinGroup.mk _
  rw [← map_mul, ← map_mul]
  apply (pgl_eq_iff_unit_smul_matrix _ _).mpr
  refine ⟨Units.mk0 v hd, ?_⟩
  change v • (!![(z : ℂ), 0; 0, 1] * eigenbasisMatrix) = _
  rw [← Matrix.smul_mul, hdiag]
  exact he

theorem circle_value_read (z : OnePoint ℝ) (hz : PencilGroupKind.circular.Valid z) :
    circleEigenbasis * Matrix.ProjGenLinGroup.map Complex.ofRealHom
      (PencilGroupKind.circular.value z hz) * circleEigenbasis⁻¹ =
        scalingParameterHom (Circle.toUnits (circleCayley z)) := by
  cases z with
  | infty =>
    apply circular_diagonalization 1 0 _ rfl
    · simp [Complex.I_ne_zero]
    · simp
  | coe t =>
    apply circular_diagonalization t 1 _ rfl
    · exact circleCayley_denominator t
    · change (1 - Complex.I * (t : ℂ)) * (circleCayley (t : OnePoint ℝ) : ℂ) =
        1 + Complex.I * t
      rw [circleCayley_coe, mul_div_cancel₀ _ (circleCayley_denominator t)]

@[expose] def conjugateReadout {F : Type*} [Field F] (Q : PGL(2, F)) (S : Subgroup (PGL(2, F))) :
    S →* PGL(2, F) := (MulAut.conj Q⁻¹).toMonoidHom.comp S.subtype

theorem countable_defects_of_readout {G H K : Type*} [Group G] [CommGroup H] [Group K]
    {I : Set ℝ} (η : I → G) (α : I → H) (φ : G →* K) (hφ : Function.Injective φ)
    (ψ : H →* K) (he : ∀ x, φ (η x) = ψ (α x)) {D : Subgroup H} (hD : (D : Set H).Countable)
    (hα : ∀ (x y : I) (hxy : (x : ℝ) + (y : ℝ) ∈ I),
      α ⟨(x : ℝ) + (y : ℝ), hxy⟩ * (α x)⁻¹ * (α y)⁻¹ ∈ D) :
    (localMultiplicativeDefects η).Countable := by
  apply ((hD.image ψ).preimage hφ).mono
  rintro _ ⟨x, y, hxy, rfl⟩
  let t : I := ⟨(x : ℝ) + (y : ℝ), hxy⟩
  refine ⟨α t * (α x)⁻¹ * (α y)⁻¹, hα x y hxy, ?_⟩
  have hd : α t * (α x)⁻¹ * (α y)⁻¹ = α t / (α x * α y) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  change ψ (α t * (α x)⁻¹ * (α y)⁻¹) = φ (η t / (η x * η y))
  simp only [hd, map_div, map_mul, he]

end LowDimensionalTopology.Geometry.GeodesicRigidity
