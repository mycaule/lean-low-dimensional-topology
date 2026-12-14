module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionCopyComponents
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryAxisOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedGeodesics
/-!
# Exchanged intrinsic cuff copies preserve the actual ambient axis direction

The actual quotient reflection and the canonical SL cover comparison identify
its original physical component. A deck that aligns a reflected axis while
preserving this component would fix that intrinsic cuff copy. Therefore an
exchanged copy forces the aligned negative lift to move the component. The
true local frontier and side/clock dichotomy then produce the positive axis
clock c+t. The final producer starts only from the given original involution
and its actual pants/cuff preservation. Selected seam matching and the full
marked-family squared phase remain separate obligations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

private theorem line_alignment_conjugate
    (L : HalfPlaneLine) (S B g : GL (Fin 2) ℝ)
    (hL : (L.realGLMap S).realGLMap (B * (S * g * S⁻¹)) = L.realGLMap S) :
    L.realGLMap ((S⁻¹ * B * S) * g) = L := by
  apply HalfPlaneLine.carrier_injective
  have h := congrArg (fun T : Set ℍ => (S⁻¹ • · : ℍ → ℍ) '' T)
    (congrArg HalfPlaneLine.carrier hL)
  simp only [HalfPlaneLine.realGLMap_carrier, image_image,
    mul_smul, inv_smul_smul] at h ⊢
  simpa only [image_id'] using h

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.exchanged_copy_moves_normalized_component
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : ∀ u : ℍ, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (S • u) =
      D.model.halfPlaneCover u)
    (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3))
    (hcopies : ∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve)
    (hFK : F '' D.kernel = D.kernel)
    (g : GL (Fin 2) ℝ)
    (hcover : ∀ u, D.model.halfPlaneCover (g • u) = F (D.model.halfPlaneCover u))
    (i : Fin 3) (hi : perm i ≠ i) (L : HalfPlaneLine)
    (haxis : range (D.cuff i).curve = D.model.halfPlaneCover '' L.carrier)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : ∀ u, M.halfPlaneCover (B • u) = M.halfPlaneCover u)
    (hL : (L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ B *
        (Matrix.SpecialLinearGroup.mapGL ℝ S * g * (Matrix.SpecialLinearGroup.mapGL ℝ S)⁻¹)) =
      L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)) :
    let G := Matrix.SpecialLinearGroup.mapGL ℝ B *
      (Matrix.SpecialLinearGroup.mapGL ℝ S * g * (Matrix.SpecialLinearGroup.mapGL ℝ S)⁻¹)
    (G • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' C)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val) ≠
        connectedComponentIn (M.halfPlaneCover ⁻¹' C)
          ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val) := by
  let W := D.model.halfPlaneCover ⁻¹' D.kernel
  let V := connectedComponentIn (M.halfPlaneCover ⁻¹' C)
    ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val)
  let s : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ S
  let b : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ B
  let f : GL (Fin 2) ℝ := s * g * s⁻¹
  have hW : (g • · : ℍ → ℍ) ⁻¹' W = W := by
    ext u
    change D.model.halfPlaneCover (g • u) ∈ D.kernel ↔ D.model.halfPlaneCover u ∈ D.kernel
    rw [hcover]
    have h : F (D.model.halfPlaneCover u) ∈ F '' D.kernel ↔
        D.model.halfPlaneCover u ∈ D.kernel := F.injective.mem_set_image
    rwa [hFK] at h
  have hgW : (g • · : ℍ → ℍ) '' W = W := by
    have h := (hGLIsometry g).toHomeomorph.image_preimage W
    change (g • · : ℍ → ℍ) '' ((g • · : ℍ → ℍ) ⁻¹' W) = W at h
    rwa [hW] at h
  have hSW : (s • · : ℍ → ℍ) '' W = V := D.canonical_halfPlane_kernel_component S hS
  have hfV : (f • · : ℍ → ℍ) '' V = V := by
    rw [← hSW, image_image]
    have he : (fun u : ℍ => f • (s • u)) = fun u => s • (g • u) := by
      funext u
      simp only [f, mul_smul, inv_smul_smul]
    rw [he, ← image_image, hgW]
  change ((b * f) • · : ℍ → ℍ) '' V ≠ V
  intro hmove
  have hbV : (B • · : ℍ → ℍ) '' V = V := by
    calc
      (B • · : ℍ → ℍ) '' V = (b • · : ℍ → ℍ) '' ((f • · : ℍ → ℍ) '' V) := by rw [hfV]; rfl
      _ = ((b * f) • · : ℍ → ℍ) '' V := by simp only [image_image, mul_smul]
      _ = V := hmove
  have hown : L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (S⁻¹ * B * S) * g) = L := by
    simpa only [map_mul, map_inv] using line_alignment_conjugate L s b g hL
  exact hi (D.copy_fixed_of_component_preserving_axis_deck S hS B hB hbV F perm hcopies
    g hcover i L haxis hown)

theorem OriginalFNIntrinsicPants.exchanged_copy_axis_clock
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcanonical : ∀ u : ℍ, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (S • u) =
      D.model.halfPlaneCover u)
    (hS : ∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u))
    (J : X ≃ₜ X) (hJC : J '' C = C)
    (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3))
    (hprojection : ∀ x, D.projection (F x) = J (D.projection x))
    (hcopies : ∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve)
    (hFK : F '' D.kernel = D.kernel)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ u, D.model.halfPlaneCover (g • u) = F (D.model.halfPlaneCover u))
    (i : Fin 3) (hi : perm i ≠ i)
    (hJq : J '' range (globalCuff i).curve = range (globalCuff i).curve) :
    ∃ (L : HalfPlaneLine) (k n : GL (Fin 2) ℝ),
      k.val.det < 0 ∧ 0 < n.val.det ∧
      (∀ u, M.halfPlaneCover (k • u) = J (M.halfPlaneCover u)) ∧
      range (globalCuff i).curve = M.halfPlaneCover '' L.carrier ∧
      range (normalizerGeodesic n) = L.carrier ∧
      ∃ c : ℝ, ∀ t, k • normalizerGeodesic n t = normalizerGeodesic n (c + t) := by
  let coord : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let z : M.halfPlaneCover ⁻¹' C := ⟨coord.symm D.seed.val, by
    change M.discCover (coord (coord.symm D.seed.val)) ∈ C
    rw [coord.apply_symm_apply]
    exact D.seed.property⟩
  let V := connectedComponentIn (M.halfPlaneCover ⁻¹' C) z.val
  let W := D.model.halfPlaneCover ⁻¹' D.kernel
  let s : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ S
  let G : GL (Fin 2) ℝ := s * g * s⁻¹
  have hGneg : G.val.det < 0 := by
    change Matrix.det (S.val * g.val * S⁻¹.val) < 0
    rw [Matrix.det_mul, Matrix.det_mul, S.det_coe, S⁻¹.det_coe, one_mul, mul_one]
    exact hg
  have hGcover (u : ℍ) : M.halfPlaneCover (G • u) = J (M.halfPlaneCover u) := by
    change M.halfPlaneCover
      ((Matrix.SpecialLinearGroup.mapGL ℝ S * g * (Matrix.SpecialLinearGroup.mapGL ℝ S)⁻¹) • u) = _
    rw [← map_inv, mul_smul, mul_smul]
    change M.halfPlaneCover (S • (g • (S⁻¹ • u))) = _
    rw [← hS, hcover, hprojection, hS, smul_inv_smul]
  obtain ⟨Γ, hΓ, hp⟩ := D.model.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, _γ, _hγ, _hperiod, _hfull⟩ :=
    (D.cuff i).exists_actual_hyperbolic_axis_lift hp
  let L₀ := hHyperbolicAxis A hA ht
  let L := L₀.realGLMap s
  have haxis : range (D.cuff i).curve = D.model.halfPlaneCover '' L₀.carrier :=
    (D.cuff i).trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  have hL : L.carrier = (S • · : ℍ → ℍ) '' L₀.carrier := L₀.realGLMap_carrier s
  obtain ⟨q, _hq, hqsimple, hqtrace, _hqprefix, _hqlength⟩ := D.projected_cuff_as_original_geodesic S hS i
  have hqaxis : range q.curve = M.halfPlaneCover '' L.carrier := by
    calc
      range q.curve = D.projection '' range (D.cuff i).curve :=
        hqtrace.trans (D.projection_image_cuff i).symm
      _ = M.halfPlaneCover '' L.carrier := by
        rw [haxis, hL, image_image, image_image]
        congr 1
        exact funext hS
  obtain ⟨B, hB, hkneg, hkcover, hkaxis⟩ :=
    M.exists_negative_simple_cuff_axis_normalization q hqsimple L hqaxis J
      (by simpa only [hqtrace] using hJq) G hGneg hGcover
  let k : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ B * G
  have hmove : (k • · : ℍ → ℍ) '' V ≠ V :=
    D.exchanged_copy_moves_normalized_component S hcanonical F perm hcopies hFK g hcover
      i hi L₀ haxis B hB hkaxis
  have hSW : (S • · : ℍ → ℍ) '' W = V := D.canonical_halfPlane_kernel_component S hcanonical
  have hqfront : range (D.cuff i).curve ⊆ frontier D.kernel := by
    have hc : range (D.cuff i).curve ∈ range (fun j => range (D.cuff j).curve) := mem_range_self i
    rw [D.frontier_census] at hc
    obtain ⟨a, _ha, ha⟩ := hc
    rw [← ha]
    exact connectedComponentIn_subset _ _
  have hL₀front : L₀.carrier ⊆ frontier W := by
    rw [← D.model.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      D.model.halfPlaneCover_covering.continuous D.kernel]
    intro u hu
    exact hqfront (haxis.symm ▸ ⟨u, hu, rfl⟩)
  have hLV : L.carrier ⊆ frontier V := by
    rw [hL, ← hSW]
    change (hSLIsometry S).toHomeomorph '' L₀.carrier ⊆
      frontier ((hSLIsometry S).toHomeomorph '' W)
    rw [← (hSLIsometry S).toHomeomorph.image_frontier]
    exact image_mono hL₀front
  have hCcl : L.carrier ⊆ closure V := hLV.trans frontier_subset_closure
  have hLfront : M.halfPlaneCover '' L.carrier ⊆ frontier C := by
    rintro x ⟨u, hu, rfl⟩
    have hv := frontier_connectedComponentIn_open_subset
      (D.pants.1.preimage M.halfPlaneCover_covering.continuous) z.val (hLV hu)
    rw [← M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous C] at hv
    exact hv
  obtain ⟨n, hn, hnrange, hcase⟩ := M.original_pants_axis_component_orientation
    D.pants z J hJC k hkneg hkcover L hkaxis hLfront hCcl
  rcases hcase with ⟨hkeep, _hclock⟩ | ⟨_hchange, c, hclock⟩
  · exact False.elim (hmove hkeep)
  · exact ⟨L, k, n, hkneg, hn, hkcover, hqtrace.symm.trans hqaxis, hnrange, c, hclock⟩

/-- The given original involution itself produces the actual quotient
reflection and exchanged-copy clocks; none are supplied as certificates. -/
theorem OriginalFNIntrinsicPants.exists_given_reflection_exchanged_copy_clocks
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C)
    (hJcuffs : ∀ i, J '' range (globalCuff i).curve = range (globalCuff i).curve) :
    ∃ (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3)) (g : GL (Fin 2) ℝ),
      (∀ u : ℍ, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (S • u) =
        D.model.halfPlaneCover u) ∧
      (∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u)) ∧
      g.val.det < 0 ∧ (∀ x, D.projection (F x) = J (D.projection x)) ∧
      Function.Involutive F ∧ F '' D.kernel = D.kernel ∧
      F '' closure D.kernel = closure D.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve) ∧
      (∀ u, D.model.halfPlaneCover (g • u) = F (D.model.halfPlaneCover u)) ∧
      (∀ x y, D.model.distance (F x) (F y) = D.model.distance x y) ∧
      ∀ i, perm i ≠ i → ∃ (L : HalfPlaneLine) (k n : GL (Fin 2) ℝ),
        k.val.det < 0 ∧ 0 < n.val.det ∧
        (∀ u, M.halfPlaneCover (k • u) = J (M.halfPlaneCover u)) ∧
        range (globalCuff i).curve = M.halfPlaneCover '' L.carrier ∧
        range (normalizerGeodesic n) = L.carrier ∧
        ∃ c : ℝ, ∀ t, k • normalizerGeodesic n t = normalizerGeodesic n (c + t) := by
  obtain ⟨S, hcanonical, hS⟩ := D.exists_canonical_projection_realSL
  obtain ⟨F, perm, g, hg, hprojection, hinv, hK, hcl, hcopies, hcover, hdist⟩ :=
    D.exists_negative_matrix_induced_reflection J hJ hJC
  refine ⟨S, F, perm, g, hcanonical, hS, hg, hprojection, hinv, hK, hcl, hcopies, hcover, hdist, ?_⟩
  intro i hi
  exact D.exchanged_copy_axis_clock S hcanonical hS J hJC F perm hprojection hcopies hK
    g hg hcover i hi (hJcuffs i)

end LowDimensionalTopology.Geometry.Teichmuller
