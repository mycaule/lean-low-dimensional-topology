module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionOrientation
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport
/-!
# Actual reflected cuffs in the same original intrinsic FN model

The given reflection constructs genuine original closed geodesics with the
literal curves r_i(t) = F(q_i(t)), retaining arbitrary original clocks. The
existing covering-isometry construction supplies all BV prefixes and complete
lengths. The actual frontier permutation identifies their full cuff images,
and the original BV phase is preserved on the same two transported feet in
these image-curve orientations. This does not identify that orientation with
the canonical target cuff orientation or prove selected seam-foot matching.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- Produce actual image cuffs, simplicity, full BV prefixes and literal
phase transport from the given original J, without supplied image curves or
covering/length/phase certificates. -/
theorem OriginalFNIntrinsicPants.exists_actual_reflected_cuffs
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3)) (g : GL (Fin 2) ℝ)
      (r : Fin 3 → OriginalClosedGeodesic D.model)
      (hcurve : ∀ i t, (r i).curve t = F ((D.cuff i).curve t))
      (hsimple : ∀ i, Function.Injective
        ((r i).periodic.lift : AddCircle (1 : ℝ) → D.Extension)),
      g.val.det < 0 ∧
      (∀ z, D.model.halfPlaneCover (g • z) = F (D.model.halfPlaneCover z)) ∧
      (∀ x y, D.model.distance (F x) (F y) = D.model.distance x y) ∧
      (∀ x, D.projection (F x) = J (D.projection x)) ∧
      Function.Involutive F ∧ F '' D.kernel = D.kernel ∧
      F '' closure D.kernel = closure D.kernel ∧
      (∀ i, range (r i).curve = range (D.cuff (perm i)).curve) ∧
      (∀ i, (r i).length = (D.cuff i).length) ∧
      (∀ i (u : I), D.model.rectifiableCurveLength (originalCuffPrefixPiece (r i) u) =
        D.model.rectifiableCurveLength (originalCuffPrefixPiece (D.cuff i) u)) ∧
      ∀ i (c₀ c₁ : range (D.cuff i).curve),
        originalCuffTwistPhase (r i) (hsimple i)
          (originalCuffMappedFoot (D.cuff i) (r i) F (hcurve i) c₀)
          (originalCuffMappedFoot (D.cuff i) (r i) F (hcurve i) c₁) =
            originalCuffTwistPhase (D.cuff i) (D.simple i) c₀ c₁ := by
  obtain ⟨F, perm, g, hg, hπ, hinv, hK, hcl, hperm, hcover, hdist⟩ :=
    D.exists_negative_matrix_induced_reflection J hJ hJC
  have himages (i : Fin 3) := D.model.exists_image_original_closed_geodesic
    D.model F (hGLIsometry g) hcover (D.cuff i)
  choose r hr hprefix hlength using himages
  have hsimple (i : Fin 3) : Function.Injective
      ((r i).periodic.lift : AddCircle (1 : ℝ) → D.Extension) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    apply D.simple i
    change (D.cuff i).curve s = (D.cuff i).curve t
    apply F.injective
    rw [← hr i s, ← hr i t]
    exact hst
  refine ⟨F, perm, g, r, hr, hsimple, hg, hcover, hdist, hπ, hinv, hK, hcl, ?_, hlength, hprefix, ?_⟩
  · intro i
    calc
      range (r i).curve = range ((F : D.Extension → D.Extension) ∘ (D.cuff i).curve) :=
        congrArg range (funext (hr i))
      _ = F '' range (D.cuff i).curve := range_comp F (D.cuff i).curve
      _ = range (D.cuff (perm i)).curve := hperm i
  · intro i c₀ c₁
    exact (originalCuffTwistPhase_of_covering_isometry (D.cuff i) (r i) (D.simple i)
      (hsimple i) F (hGLIsometry g) hcover (hr i)).2 c₀ c₁
end LowDimensionalTopology.Geometry.Teichmuller
