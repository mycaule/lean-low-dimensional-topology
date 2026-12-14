module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsExchangedCopyPhase
/-!
# One actual given reflection and both global-cuff BV phase branches

A fixed intrinsic copy supplies a genuine same-cover axis normalization in
its independent model. The real entire kernel preimage is preconnected and
lies off that axis. After the actual SL comparison to the ambient cover, the
negative lift preserves this true region and reverses any original global
cuff clock, giving full BV phase inversion. The exchanged-copy branch instead
preserves that phase. Both conclusions belong to ONE produced F/permutation,
with all actual covering, projection, kernel and metric facts retained.
The original selected-seam and whole marked-family squared phase remain open.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.global_phase_inverse_of_fixed_copy
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : ∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u))
    (J : X ≃ₜ X) (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3))
    (hprojection : ∀ x, D.projection (F x) = J (D.projection x))
    (hkernel : F '' D.kernel = D.kernel)
    (hcopies : ∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ u, D.model.halfPlaneCover (g • u) = F (D.model.halfPlaneCover u))
    (i : Fin 3) (hi : perm i = i)
    (hq : Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hJq : J '' range (globalCuff i).curve = range (globalCuff i).curve)
    (c₀ c₁ : range (globalCuff i).curve) :
    originalCuffTwistPhase (globalCuff i) hq
      (originalCuffReflectionFoot (globalCuff i) J hJq c₀)
      (originalCuffReflectionFoot (globalCuff i) J hJq c₁) =
        (originalCuffTwistPhase (globalCuff i) hq c₀ c₁)⁻¹ := by
  obtain ⟨A, hA, ht, B, _hAdeck, _hcov, haxis, _hBdeck, hkneg, hkcover, hkL⟩ :=
    D.negative_axis_normalization_of_fixed_copy F perm hcopies g hg hcover i hi
  let L₀ := hHyperbolicAxis A hA ht
  let k : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ B * g
  let s : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ S
  let G : GL (Fin 2) ℝ := s * k * s⁻¹
  let L := L₀.realGLMap s
  let V := D.model.halfPlaneCover ⁻¹' D.kernel
  let W := (s • · : ℍ → ℍ) '' V
  have hGneg : G.val.det < 0 := by
    change Matrix.det (S.val * k.val * S⁻¹.val) < 0
    rw [Matrix.det_mul, Matrix.det_mul, S.det_coe, S⁻¹.det_coe, one_mul, mul_one]
    exact hkneg
  have hGcover (u : ℍ) : M.halfPlaneCover (G • u) = J (M.halfPlaneCover u) := by
    change M.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ S * k *
      (Matrix.SpecialLinearGroup.mapGL ℝ S)⁻¹) • u) = _
    rw [← map_inv, mul_smul, mul_smul]
    change M.halfPlaneCover (S • (k • (S⁻¹ • u))) = _
    rw [← hS, hkcover, hprojection, hS, smul_inv_smul]
  have hact (u : ℍ) : G • (s • u) = s • (k • u) := by
    simp only [G, mul_smul, inv_smul_smul]
  have hL : L.carrier = (s • · : ℍ → ℍ) '' L₀.carrier := L₀.realGLMap_carrier s
  have hGL : L.realGLMap G = L := by
    apply HalfPlaneLine.carrier_injective
    rw [L.realGLMap_carrier, hL, image_image]
    have he : (fun u => G • (s • u)) = fun u : ℍ => s • (k • u) := funext hact
    rw [he, ← image_image, ← L₀.realGLMap_carrier k, hkL]
  have htrace : range (globalCuff i).curve = M.halfPlaneCover '' L.carrier := by
    rw [← D.projection_image_cuff i, haxis, hL, image_image, image_image]
    congr 1
    exact funext hS
  obtain ⟨hV, hVne⟩ := D.halfPlane_kernel_preconnected
  have hW : IsPreconnected W := hV.image _ (hGLIsometry s).continuous.continuousOn
  have hWne : W.Nonempty := hVne.image _
  have hoff : Disjoint V L₀.carrier := by
    apply disjoint_left.mpr
    intro u huV huL
    have hc : range (D.cuff i).curve ∈ range (fun j => range (D.cuff j).curve) := mem_range_self i
    rw [D.frontier_census] at hc
    obtain ⟨x, _hx, hx⟩ := hc
    have hpu : D.model.halfPlaneCover u ∈ range (D.cuff i).curve :=
      haxis.symm ▸ ⟨u, huL, rfl⟩
    have hpc : D.model.halfPlaneCover u ∈ connectedComponentIn (frontier D.kernel) x := hx.symm ▸ hpu
    have hfu : D.model.halfPlaneCover u ∈ frontier D.kernel := connectedComponentIn_subset _ _ hpc
    rw [D.kernel_isHyperbolicPairOfPants.1.frontier_eq] at hfu
    exact hfu.2 huV
  have hWoff : Disjoint W L.carrier := by
    apply disjoint_left.mpr
    rintro u ⟨v, hv, rfl⟩ huL
    rw [hL] at huL
    obtain ⟨w, hw, he⟩ := huL
    have hwv : w = v := (hGLIsometry s).injective he
    exact disjoint_left.mp hoff hv (hwv ▸ hw)
  have hpre : (k • · : ℍ → ℍ) ⁻¹' V = V := by
    ext u
    change D.model.halfPlaneCover (k • u) ∈ D.kernel ↔ D.model.halfPlaneCover u ∈ D.kernel
    rw [hkcover]
    have h := F.injective.mem_set_image (s := D.kernel) (a := D.model.halfPlaneCover u)
    rwa [hkernel] at h
  have hkV : (k • · : ℍ → ℍ) '' V = V := by
    have h := (hGLIsometry k).toHomeomorph.image_preimage V
    change (k • · : ℍ → ℍ) '' ((k • · : ℍ → ℍ) ⁻¹' V) = V at h
    rwa [hpre] at h
  have hGW : (G • · : ℍ → ℍ) '' W = W := by
    rw [show W = (s • · : ℍ → ℍ) '' V from rfl, image_image]
    rw [show (fun u => G • (s • u)) = fun u : ℍ => s • (k • u) from funext hact,
      ← image_image, hkV]
  obtain ⟨γ, κ, hγ, hγrange, hκcont, hκmono, hproj, hperiod⟩ :=
    (globalCuff i).exists_arclength_coordinate_on_covering_line hq L htrace
  obtain ⟨c, hclock⟩ := negative_realGL_geodesic_reversal_of_preconnected_region
    G hGneg L hGL W hW hWne hWoff hGW γ hγ.1 hγrange
  exact originalCuffTwistPhase_of_axis_reflection (globalCuff i) hq J hJq (hGLIsometry G)
    hGcover hγ hκcont hκmono hproj hperiod c hclock c₀ c₁
/-- One actual given-J quotient action supplies both branches of the
original GLOBAL cuff phase law, according to its actual intrinsic copies. -/
theorem OriginalFNIntrinsicPants.exists_given_reflection_global_copy_phase_law
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C)
    (hq : ∀ i, Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hJcuffs : ∀ i, J '' range (globalCuff i).curve = range (globalCuff i).curve) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3)) (g : GL (Fin 2) ℝ),
      g.val.det < 0 ∧ (∀ x, D.projection (F x) = J (D.projection x)) ∧
      Function.Involutive F ∧ F '' D.kernel = D.kernel ∧
      F '' closure D.kernel = closure D.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve) ∧
      (∀ u, D.model.halfPlaneCover (g • u) = F (D.model.halfPlaneCover u)) ∧
      (∀ x y, D.model.distance (F x) (F y) = D.model.distance x y) ∧
      ∀ i (c₀ c₁ : range (globalCuff i).curve),
        originalCuffTwistPhase (globalCuff i) (hq i)
          (originalCuffReflectionFoot (globalCuff i) J (hJcuffs i) c₀)
          (originalCuffReflectionFoot (globalCuff i) J (hJcuffs i) c₁) =
        if perm i = i then (originalCuffTwistPhase (globalCuff i) (hq i) c₀ c₁)⁻¹
        else originalCuffTwistPhase (globalCuff i) (hq i) c₀ c₁ := by
  classical
  obtain ⟨S, F, perm, g, _hcanonical, hS, hg, hprojection, hinv, hK, hcl,
      hcopies, hcover, hdist, hclocks⟩ :=
    D.exists_given_reflection_exchanged_copy_clocks J hJ hJC hJcuffs
  refine ⟨F, perm, g, hg, hprojection, hinv, hK, hcl, hcopies, hcover, hdist, ?_⟩
  intro i c₀ c₁
  by_cases hi : perm i = i
  · rw [ite_eq_left hi]
    exact D.global_phase_inverse_of_fixed_copy S hS J F perm hprojection hK hcopies
      g hg hcover i hi (hq i) (hJcuffs i) c₀ c₁
  · rw [ite_eq_right hi]
    obtain ⟨L, k, n, _hk, hn, hkcover, htrace, hnrange, c, hclock⟩ := hclocks i hi
    exact originalCuffTwistPhase_of_normalizer_translation (globalCuff i) (hq i) J (hJcuffs i)
      k n hn hkcover (by rw [hnrange]; exact htrace) c hclock c₀ c₁

end LowDimensionalTopology.Geometry.Teichmuller
