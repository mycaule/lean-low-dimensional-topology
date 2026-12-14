module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskGlobalDual
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.KleinDeckMatrices

/-! # Native carrier equations and their transported normal columns -/

@[expose] public section
noncomputable section

open Set Function Matrix
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Envelope Collapse

private theorem column_nonzero (z : ℍ) :
    complexAffineLift (halfPlaneKleinCoordinate z) ≠ 0 :=
  fun h => one_ne_zero (congrFun h 2)

private def kleinProjectivePoint (z : ℍ) : Projectivization ℝ Column :=
  Projectivization.mk ℝ (complexAffineLift (halfPlaneKleinCoordinate z)) (column_nonzero z)

private theorem kleinProjectivePoint_injective : Injective kleinProjectivePoint := by
  intro x y h
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _
    (column_nonzero x) (column_nonzero y)).mp h
  have he := congrFun hs 2
  change s * 1 = 1 at he
  have hs1 : s = 1 := by simpa only [mul_one] using he
  rw [hs1, one_smul] at hs
  apply halfPlaneKleinCoordinate_injective
  exact Complex.ext (congrFun hs 0).symm (congrFun hs 1).symm

theorem proportional_of_native_line {u v : Column} (hu : u ≠ 0) (hv : v ≠ 0)
    (L : HalfPlaneLine)
    (hL : ∀ z ∈ L.carrier, u ⬝ᵥ complexAffineLift (halfPlaneKleinCoordinate z) = 0)
    (hL' : ∀ z ∈ L.carrier, v ⬝ᵥ complexAffineLift (halfPlaneKleinCoordinate z) = 0) :
    Proportional u v := by
  let f := dotProductEquiv ℝ (Fin 3) u
  let g := dotProductEquiv ℝ (Fin 3) v
  have hf : f ≠ 0 := fun h => hu ((dotProductEquiv ℝ (Fin 3)).injective
    (h.trans (map_zero _).symm))
  have hg : g ≠ 0 := fun h => hv ((dotProductEquiv ℝ (Fin 3)).injective
    (h.trans (map_zero _).symm))
  have hfd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hgd := Module.Dual.finrank_ker_add_one_of_ne_zero hg
  rw [Module.finrank_fin_fun] at hfd hgd
  norm_num at hfd hgd
  obtain ⟨c, hc, hrange⟩ := L.exists_isometric_param
  have hcn (t : ℝ) : c t ∈ L.carrier := hrange ▸ mem_range_self t
  have hneq : kleinProjectivePoint (c 0) ≠ kleinProjectivePoint (c 1) :=
    kleinProjectivePoint_injective.ne (hc.injective.ne zero_ne_one)
  have hker : LinearMap.ker f = LinearMap.ker g := by
    apply Projectivization.line_unique hneq _ _ (by omega) (by omega)
    · exact (Submodule.mk_mem_projectivization_iff _ (column_nonzero _)).mpr (hL _ (hcn 0))
    · exact (Submodule.mk_mem_projectivization_iff _ (column_nonzero _)).mpr (hL _ (hcn 1))
    · exact (Submodule.mk_mem_projectivization_iff _ (column_nonzero _)).mpr (hL' _ (hcn 0))
    · exact (Submodule.mk_mem_projectivization_iff _ (column_nonzero _)).mpr (hL' _ (hcn 1))
  apply proportional_of_same_kernel hu hv
  intro w
  exact show w ∈ LinearMap.ker f ↔ w ∈ LinearMap.ker g from hker ▸ Iff.rfl

def graphPlane (p : Point) : Submodule ℝ Column := LinearMap.ker (incidentForm (.inr p))

theorem graphPlane_finrank (p : Point) : Module.finrank ℝ (graphPlane p) = 2 := by
  have hn : incidentForm (.inr p) ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (![0, 1, 0] : Column)
    change 1 - p.1*0 - p.2*0 = 0 at he
    norm_num at he
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [Module.finrank_fin_fun] at hd
  exact Nat.add_right_cancel (hd.trans (by norm_num))

theorem mem_mapped_graphPlane (A : Matrix3) (p : Point) (v : Column) :
    v ∈ mappedKleinPlane A (graphPlane p) ↔ imageColumn (dualMatrix A) p ⬝ᵥ v = 0 := by
  rw [dualMatrix_dot]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change incidentForm (.inr p) (A⁻¹.val.mulVec (A.val.mulVec w)) = 0
    rw [column_cancel_left]
    exact hw
  · intro h
    exact ⟨A⁻¹.val.mulVec v, h, column_cancel A v⟩

theorem mappedKleinPlane_deck (A : Matrix3) (P : Submodule ℝ Column)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ)
    (hz : complexAffineLift (halfPlaneKleinCoordinate z) ∈ mappedKleinPlane A P) :
    complexAffineLift (halfPlaneKleinCoordinate (g • z)) ∈
      mappedKleinPlane (kleinDeckMatrix g * A) P := by
  obtain ⟨v, hv, he⟩ := hz
  obtain ⟨s, hs, hcol⟩ := kleinDeckMatrix_column g z
  have hmem : (kleinDeckMatrix g).val.mulVec (complexAffineLift (halfPlaneKleinCoordinate z)) ∈
      mappedKleinPlane (kleinDeckMatrix g * A) P := by
    refine ⟨v, hv, ?_⟩
    change (kleinDeckMatrix g * A).val.mulVec v = _
    change A.val.mulVec v = _ at he
    rw [column_mul, he]
  rw [hcol] at hmem
  exact ((mappedKleinPlane (kleinDeckMatrix g * A) P).smul_mem_iff hs.ne').mp hmem

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
