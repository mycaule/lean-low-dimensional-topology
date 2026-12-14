module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLocalBoundary

/-! Compactness of the actual original intrinsic kernel closure. A genuine
small lifted ball has only two connected original pants pieces. Each piece
is moved into the selected lift by an actual original deck transformation;
its intrinsic image is contained in the projection of a compact native ball.
The compact original ambient closure supplies a finite cover of these pieces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- A connected bounded piece in the actual original covering has relatively
compact image in the SAME chosen-lift kernel, by a real original deck move. -/
theorem pantsOriginalKernel_bounded_piece_compact
    (hP : IsHyperbolicPairOfPants M P) (S : Set ℍ) (hS : IsPreconnected S)
    (hSP : ∀ w ∈ S, M.halfPlaneCover w ∈ P)
    (u : ℍ) (r : ℝ) (hSb : S ⊆ Metric.closedBall u r) :
    ∃ K : Set (PantsNielsenExtension M P z), IsCompact K ∧
      ∀ w (hw : w ∈ S), (pantsNielsenKernelHomeomorph M P z hP
        ⟨M.halfPlaneCover w, hSP w hw⟩).val ∈ K := by
  by_cases hne : S.Nonempty
  · obtain ⟨v, hv⟩ := hne
    let E := pantsNielsenKernelHomeomorph M P z hP
    let N := pantsNielsenExtensionModel M P z
    let F : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
    have hpK := (E ⟨M.halfPlaneCover v, hSP v hv⟩).property
    obtain ⟨a, ha, haE⟩ := (pantsNielsenExtensionModel_component_image M P z).symm.subset hpK
    have hma : M.discCover a = M.halfPlaneCover v := by
      calc
        M.discCover a = pantsNielsenExtensionProjection M P z (N.discCover a) := rfl
        _ = pantsNielsenExtensionProjection M P z (E ⟨M.halfPlaneCover v, hSP v hv⟩).val :=
          congrArg (pantsNielsenExtensionProjection M P z) haE
        _ = M.halfPlaneCover v := pantsNielsenExtensionProjection_kernelHomeomorph M P z hP _
    have hma' : M.halfPlaneCover (F.symm a) = M.discCover a := by
      change M.discCover (F (F.symm a)) = M.discCover a
      rw [F.apply_symm_apply]
    let := R.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
    obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v (F.symm a)).mp (hma.symm.trans hma'.symm)
    have hdeck := (hΓ g).mp hg
    let G := (hSLIsometry g).toHomeomorph
    let H : ℍ → extendedUnitDisc := F ∘ G
    have hH : Continuous H := F.continuous.comp G.continuous
    have hproject (w : ℍ) : M.discCover (H w) = M.halfPlaneCover w := hdeck w
    have hva : H v = a := by
      change F (g • v) = a
      rw [hgv, F.apply_symm_apply]
    have himage : H '' S ⊆ M.discCover ⁻¹' P := by
      rintro _ ⟨w, hw, rfl⟩
      change M.discCover (H w) ∈ P
      rw [hproject]
      exact hSP w hw
    have hHC : H '' S ⊆ connectedComponentIn (M.discCover ⁻¹' P) z.val := by
      have h := (hS.image H hH.continuousOn).subset_connectedComponentIn ⟨v, hv, hva⟩ himage
      rwa [← connectedComponentIn_eq ha] at h
    let K := N.halfPlaneCover '' (G '' Metric.closedBall u r)
    refine ⟨K, ((isCompact_closedBall u r).image G.continuous).image
      N.halfPlaneCover_covering.continuous, ?_⟩
    intro w hw
    have hwC := hHC (mem_image_of_mem H hw)
    have hsq := pantsNielsenExtensionModel_kernel_projection M P z hP ⟨H w, hwC⟩
    have harg : (⟨M.discCover (H w), connectedComponentIn_subset (M.discCover ⁻¹' P) z.val hwC⟩ : P) =
        ⟨M.halfPlaneCover w, hSP w hw⟩ := Subtype.ext (hproject w)
    rw [harg] at hsq
    rw [hsq]
    exact ⟨G w, ⟨w, hSb hw, rfl⟩, rfl⟩
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro w hw
    exact (hne ⟨w, hw⟩).elim

/-- Near every actual ambient closure point, the original kernel image is
contained in two genuine compact projected balls, allowing both intrinsic sides. -/
theorem pantsOriginalKernel_locally_compact_image
    (hP : IsHyperbolicPairOfPants M P) (x : X) (hx : x ∈ closure P) :
    ∃ (O : Set X) (K : Set (PantsNielsenExtension M P z)),
      IsOpen O ∧ x ∈ O ∧ IsCompact K ∧
      ∀ p : P, p.val ∈ O → (pantsNielsenKernelHomeomorph M P z hP p).val ∈ K := by
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x
  obtain ⟨r, hr, _hinj, _hc, S, T, hS, hT, hST⟩ :=
    hP.exists_halfPlane_ball_two_pieces M P u (hu.symm ▸ hx)
  have hSP (w : ℍ) (hw : w ∈ S) : M.halfPlaneCover w ∈ P :=
    (hST ▸ (show w ∈ S ∪ T from Or.inl hw)).1
  have hTP (w : ℍ) (hw : w ∈ T) : M.halfPlaneCover w ∈ P :=
    (hST ▸ (show w ∈ S ∪ T from Or.inr hw)).1
  have hSb : S ⊆ Metric.closedBall u r := fun w hw => Metric.ball_subset_closedBall
    (hST ▸ (show w ∈ S ∪ T from Or.inl hw)).2
  have hTb : T ⊆ Metric.closedBall u r := fun w hw => Metric.ball_subset_closedBall
    (hST ▸ (show w ∈ S ∪ T from Or.inr hw)).2
  obtain ⟨K₁, hK₁, hS₁⟩ := pantsOriginalKernel_bounded_piece_compact M P z hP S hS hSP u r hSb
  obtain ⟨K₂, hK₂, hT₂⟩ := pantsOriginalKernel_bounded_piece_compact M P z hP T hT hTP u r hTb
  refine ⟨M.halfPlaneCover '' Metric.ball u r, K₁ ∪ K₂,
    M.halfPlaneCover_covering.isOpenMap _ Metric.isOpen_ball,
    ⟨u, Metric.mem_ball_self hr, hu⟩, hK₁.union hK₂, ?_⟩
  intro p hp
  obtain ⟨w, hw, hwp⟩ := hp
  have hwP : M.halfPlaneCover w ∈ P := hwp.symm ▸ p.property
  have hwST : w ∈ S ∪ T := hST.symm ▸ (show w ∈ (M.halfPlaneCover ⁻¹' P) ∩ Metric.ball u r from ⟨hwP, hw⟩)
  rcases hwST with hwS | hwT
  · apply Or.inl
    have hp' : (⟨M.halfPlaneCover w, hSP w hwS⟩ : P) = p := Subtype.ext hwp
    exact hp' ▸ hS₁ w hwS
  · apply Or.inr
    have hp' : (⟨M.halfPlaneCover w, hTP w hwT⟩ : P) = p := Subtype.ext hwp
    exact hp' ▸ hT₂ w hwT

/-- The closure of the SAME original chosen-lift kernel is compact. Its
two possible local sides are retained separately throughout the finite cover. -/
theorem pantsOriginalKernel_closure_isCompact (hP : IsHyperbolicPairOfPants M P) :
    IsCompact (closure (pantsNielsenKernel M P z)) := by
  classical
  let := (pantsNielsenExtensionRiemannSurface M P z).t2Space
  choose O K hO hxO hK hcontain using fun x : closure P =>
    pantsOriginalKernel_locally_compact_image M P z hP x.val x.property
  have hcover : closure P ⊆ ⋃ x : closure P, O x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hP.2.1.elim_finite_subcover O hO hcover
  let L := ⋃ x ∈ t, K x
  have hL : IsCompact L := t.isCompact_biUnion (fun x _ => hK x)
  have hsub : pantsNielsenKernel M P z ⊆ L := by
    intro y hy
    obtain ⟨p, hp⟩ := (pantsNielsenKernelHomeomorph M P z hP).surjective ⟨y, hy⟩
    obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.mp (ht (subset_closure p.property))
    have hm := hcontain x p hpx
    rw [hp] at hm
    exact mem_iUnion₂.mpr ⟨x, hxt, hm⟩
  exact hL.of_isClosed_subset isClosed_closure (closure_minimal hsub hL.isClosed)

end LowDimensionalTopology.Geometry.Surfaces
