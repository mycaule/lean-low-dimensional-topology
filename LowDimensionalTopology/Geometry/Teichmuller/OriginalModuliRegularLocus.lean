/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteOrbitRegularLocus
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliNormalReduction

/-! The open dense locus of moduli points with an injective local Bers lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ p)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "Q" => CompactGenusModuliSpace g
local notation "hfree" =>
  @LiZhongQC.s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => TeichmullerSpace.bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp


open TeichmullerSpace
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "D" => Set.range Bers

local notation "π" => originalModuliAmbientProjection R hg hgenus hΓ hp



def originalModuliRegularLocus : Set Q :=
  {m | ∃ T : Set E, T ⊆ D ∧ IsOpen T ∧ InjOn π T ∧ m ∈ π '' T}

local notation "O" => originalModuliRegularLocus R hg hgenus hΓ hp

theorem isOpen_originalModuliRegularLocus :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    IsOpen O := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro m ⟨T, hs, ho, hi, hm⟩
  have h := (QuotientGerm.open_image_quotient ho
    (fun x hx => map_nhds_originalModuliAmbientProjection R hg hgenus hΓ hp x (hs hx))).1
  exact mem_of_superset (h.mem_nhds hm) fun _ hy => ⟨T, hs, ho, hi, hy⟩

theorem dense_originalModuliRegularLocus :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    Dense O := by
  classical
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  intro m
  apply mem_closure_iff.mpr
  intro S hS hm
  obtain ⟨a, rfl⟩ := exists_originalModuliAmbientProjection_bers R hg hgenus hΓ hp m
  obtain ⟨hf, U, hU, hF⟩ := originalModuliStabilizer_local_orbit R hg hgenus hΓ hp a
  let H := MulAction.stabilizer (MappingClassGroup R) a
  let := Fintype.ofFinite H
  let F := fun χ : H => ⇑(originalModuliBersAction R hg hgenus hΓ hp χ.val)
  have hz : Bers a ∈ D := ⟨a, rfl⟩
  have hW : U ∩ D ∩ π ⁻¹' S ∈ 𝓝 (Bers a) :=
    inter_mem (inter_mem hU ((TeichmullerSpace.isOpen_range_bersCoordinates R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp).mem_nhds hz))
        ((continuousAt_originalModuliAmbientProjection R hg hgenus hΓ hp _ hz).preimage_mem_nhds
          (hS.mem_nhds hm))
  obtain ⟨V, hv, ho, hx⟩ := mem_nhds_iff.mp hW
  have hc (χ : H) : ContinuousOn (F χ) V := fun x hx =>
    (analyticAt_originalModuliBersAction R hg hgenus hΓ hp χ.val x
      (hv hx).1.2).continuousAt.continuousWithinAt
  obtain ⟨T, hT, ht, ⟨w, hw⟩, hi⟩ := QuotientGerm.exists_open_no_identifications
    F Finset.univ V ho ⟨_, hx⟩ hc
  refine ⟨π w, (hv (hT hw)).2, T, fun _ h => (hv (hT h)).1.2, ht, ?_, w, hw, rfl⟩
  intro x hx y hy he
  obtain ⟨χ, hχ⟩ := hF _ (hv (hT hx)).1.1 _ (hv (hT hy)).1.1 he
  change F χ x = y at hχ
  exact (hi χ (Finset.mem_univ _) x hx (hχ.symm ▸ hy)).symm.trans hχ

end LowDimensionalTopology.Geometry.Teichmuller
