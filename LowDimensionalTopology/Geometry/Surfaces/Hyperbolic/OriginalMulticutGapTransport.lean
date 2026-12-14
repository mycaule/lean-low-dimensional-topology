module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutGapFrontiers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutGapProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutOrderedAxisTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeChamberTwoFrontiers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeChamberHomeomorph

/-! Corresponding adjacent full cuff lifts determine the same transported
native chamber and the same original ambient pants component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {ι : Type*} [Fintype ι] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : ι → OriginalClosedGeodesic M) (r : ι → OriginalClosedGeodesic N)
    (hq : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : ∀ j, Function.Injective ((r j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (hdis : Pairwise (fun j k => Disjoint (range (q j).curve) (range (q k).curve)))
    {Γ Δ : Subgroup Deck} {reference reference' : ι → Deck}
    {b : LiZhongQC.Loop X} {b' : LiZhongQC.Loop Y} {T U : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ
      (fun j => range (q j).curve) reference b T n)
    (d' : NativeMulticutCrossingPeriodData N.halfPlaneCover Δ
      (fun j => range (r j).curve) reference' b' U n)
    (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z))
    (htrace : ∀ j, f '' range (q j).curve = range (r j).curve)
    (hframes : ∀ j, F '' range (fun u : ℝ => d.normalizer j • imaginaryAxisParam u) =
      range (fun u : ℝ => d'.normalizer j • imaginaryAxisParam u))

include hq hr hdis hF htrace hframes in
set_option backward.isDefEq.respectTransparency false in
theorem lifted_gap_image_of_homeomorphic_periods (i : Fin n) :
    F '' d.liftedGapPiece i = d'.liftedGapPiece i := by
  have hcut : f '' (⋃ j, range (q j).curve) = ⋃ j, range (r j).curve := by
    rw [image_iUnion]
    simp_rw [htrace]
  have hK : F '' (M.halfPlaneCover ⁻¹' ⋃₀ range (fun j => range (q j).curve)) =
      N.halfPlaneCover ⁻¹' ⋃₀ range (fun j => range (r j).curve) := by
    simp only [sUnion_range]
    rw [homeomorphic_cover_square_image_preimage M.halfPlaneCover N.halfPlaneCover f F hF, hcut]
  have hdisr : Pairwise (fun j k => Disjoint (range (r j).curve) (range (r k).curve)) := by
    intro j k hjk
    rw [← htrace j, ← htrace k]
    apply disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
    exact disjoint_left.mp (hdis hjk) hu (f.injective hve ▸ hv)
  let C := (d.nativeGapChamber i).transport F hK
  let D := d'.nativeGapChamber i
  let A := (HalfPlaneLine.vertical 0).realGLMap
    (Matrix.SpecialLinearGroup.mapGL ℝ (d'.normalizer i.castSucc))
  let B := (HalfPlaneLine.vertical 0).realGLMap
    (Matrix.SpecialLinearGroup.mapGL ℝ (d'.normalizer i.succ))
  have hA : range (fun u : ℝ => d'.normalizer i.castSucc • imaginaryAxisParam u) = A.carrier :=
    translated_imaginaryAxisParam_range _
  have hB : range (fun u : ℝ => d'.normalizer i.succ • imaginaryAxisParam u) = B.carrier :=
    translated_imaginaryAxisParam_range _
  have hsource := d.bordering_lines_subset_gap_frontier hdis (fun j => ⟨q j, hq j, rfl⟩) i
  have htarget := d'.bordering_lines_subset_gap_frontier hdisr (fun j => ⟨r j, hr j, rfl⟩) i
  have hfront : frontier C.val = F '' frontier (d.liftedGapPiece i) := by
    change frontier (F '' d.liftedGapPiece i) = _
    exact (F.image_frontier _).symm
  have hAC : A.carrier ⊆ frontier C.val := by
    rw [← hA, ← hframes, hfront]
    exact image_mono hsource.1
  have hBC : B.carrier ⊆ frontier C.val := by
    rw [← hB, ← hframes, hfront]
    exact image_mono hsource.2
  have hAD : A.carrier ⊆ frontier D.val := by rw [← hA]; exact htarget.1
  have hBD : B.carrier ⊆ frontier D.val := by rw [← hB]; exact htarget.2
  have hAB : Disjoint A.carrier B.carrier := by
    rw [← hA, ← hB]
    exact d'.normalizer_ranges_disjoint i.castSucc i.succ
      (ne_of_lt (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  have hpair : (range (fun j => range (r j).curve)).Pairwise Disjoint := by
    rintro P ⟨j, rfl⟩ Q ⟨k, rfl⟩ hne
    exact hdisr (fun he => hne (congrArg (fun j => range (r j).curve) he))
  have hgeo : ∀ P ∈ range (fun j => range (r j).curve), ∃ s : OriginalClosedGeodesic N,
      Function.Injective (s.periodic.lift : AddCircle (1 : ℝ) → Y) ∧ range s.curve = P := by
    rintro P ⟨j, rfl⟩
    exact ⟨r j, hr j, rfl⟩
  have he : C = D := N.nativeGeodesicCutChambers_eq_of_two_common_frontier_lines
    (range (fun j => range (r j).curve)) (finite_range _) hpair hgeo C D A B hAB hAC hAD hBC hBD
  exact congrArg Subtype.val he

include hq hr hdis hF htrace hframes in
theorem gapPiece_image_of_homeomorphic_periods (i : Fin n) :
    f '' d.gapPiece i = d'.gapPiece i := by
  have hcut : f '' (⋃ j, range (q j).curve) = ⋃ j, range (r j).curve := by
    rw [image_iUnion]
    simp_rw [htrace]
  have hcompl : f '' (⋃ j, range (q j).curve)ᶜ = (⋃ j, range (r j).curve)ᶜ := by
    rw [← hcut]
    exact f.toEquiv.image_compl _
  have hcomponent : f '' d.gapPiece i =
      connectedComponentIn (⋃ j, range (r j).curve)ᶜ
        (f (M.halfPlaneCover (d.clock (d.gapMiddle i)))) := by
    change f '' connectedComponentIn _ _ = _
    rw [f.image_connectedComponentIn (d.gap i _ (d.gapMiddle_mem i)), hcompl]
  have hmid : d'.clock (d'.gapMiddle i) ∈ d'.liftedGapPiece i :=
    mem_connectedComponentIn (d'.gap i _ (d'.gapMiddle_mem i))
  rw [← lifted_gap_image_of_homeomorphic_periods q r hq hr hdis d d' f F hF htrace hframes i] at hmid
  obtain ⟨w, hw, hwe⟩ := hmid
  have hwP : M.halfPlaneCover w ∈ d.gapPiece i := by
    rw [d.liftedGapPiece_eq_component_preimage_gapPiece i] at hw
    exact connectedComponentIn_subset (M.halfPlaneCover ⁻¹' d.gapPiece i) (d.gapSeed i).val hw
  have hbase : N.halfPlaneCover (d'.clock (d'.gapMiddle i)) ∈ f '' d.gapPiece i := by
    rw [← hwe, hF]
    exact mem_image_of_mem f hwP
  rw [hcomponent] at hbase
  exact hcomponent.trans (connectedComponentIn_eq hbase)

end LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
