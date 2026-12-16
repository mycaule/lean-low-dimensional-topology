module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNativeMarkedReflection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorUpperUniformization
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedGeodesicLengthReversal
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrum
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassHomeomorph
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFamilyPhaseCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedGeodesicLength
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Marked length under the original reflection

The target is the literal mirror of the original marked target. Minus complex
conjugation preserves every actual lifted path length, including the Lipschitz
condition in the original free-class infimum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Complex
open scoped UpperHalfPlane ComplexConjugate NNReal ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC

open Surfaces LiZhongQC

/-- Minus conjugation preserves the original hyperbolic path-length integrand. -/
theorem mirror_hypLength (c : ℝ → ℂ) :
    hypLength (fun t => -conj (c t)) = hypLength c := by
  unfold hypLength
  congr 1
  funext t
  rw [deriv.fun_neg]
  have hstar : deriv (fun t => conj (c t)) t = conj (deriv c t) := deriv.star
  rw [hstar]
  simp

/-- The same Lipschitz constant works for the actual reflected lift. -/
theorem mirror_lipschitzOn {c : ℝ → ℂ} {K : ℝ≥0}
    (hc : LipschitzOnWith K c (Icc 0 1)) :
    LipschitzOnWith K (fun t => -conj (c t)) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist (-conj (c x)) (-conj (c y)) ≤ K * dist x y
  rw [dist_neg_neg]
  simpa only [dist_eq_norm, ← map_sub, norm_conj] using
    hc.dist_le_mul x hx y hy

/-- The full original lift infimum is unchanged by minus conjugation. -/
theorem mirror_poincareLengthLoop {S : Type} [TopologicalSpace S]
    (p : ℍ → S) (σ : ℍ ≃ₜ ℍ) (hσ : ∀ z, (σ z : ℂ) = -conj (z : ℂ))
    (α : Loop S) :
    poincareLengthLoop (fun z => p (σ z)) α = poincareLengthLoop p α := by
  have hle (q : ℍ → S) :
      poincareLengthLoop q α ≤ poincareLengthLoop (fun z => q (σ z)) α := by
    unfold poincareLengthLoop
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨⟨K, hK⟩, him, hlift⟩ := hc
    refine iInf₂_le_of_le (fun t => -conj (c t))
      ⟨⟨K, mirror_lipschitzOn hK⟩, ?_, ?_⟩ (mirror_hypLength c).le
    · intro t ht
      simpa only [neg_im, conj_im, neg_neg] using him t ht
    · intro t ht h
      have he : (⟨-conj (c t), h⟩ : ℍ) = σ ⟨c t, him t ht⟩ :=
        UpperHalfPlane.ext (hσ ⟨c t, him t ht⟩).symm
      rw [he]
      exact hlift t ht (him t ht)
  have hss (z : ℍ) : σ (σ z) = z := by
    apply UpperHalfPlane.ext
    rw [hσ, hσ]
    simp
  exact le_antisymm (by simpa only [hss] using hle (fun z => p (σ z))) (hle p)

/-- The original infimum over every freely homotopic loop is mirror invariant. -/
theorem mirror_freeHomotopyLength {S : Type} [TopologicalSpace S]
    (p : ℍ → S) (σ : ℍ ≃ₜ ℍ) (hσ : ∀ z, (σ z : ℂ) = -conj (z : ℂ))
    (α : Loop S) :
    freeHomotopyLength (fun z => p (σ z)) α = freeHomotopyLength p α := by
  simp only [freeHomotopyLength, mirror_poincareLengthLoop p σ hσ]

/-- Two genuine uniformizations of the same original atlas give the same full
free-class length, without selecting a different loop or marking. -/
theorem freeHomotopyLength_uniformization_congr
    {S : Type} [TopologicalSpace S] (R : RiemannSurface S)
    {Γ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p q : ℍ → S}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hq : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Δ q)
    (α : Loop S) : freeHomotopyLength q α = freeHomotopyLength p α := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let f := Homeomorph.refl S
  obtain ⟨b, hb⟩ := hq.2.2.1 (p UpperHalfPlane.I)
  obtain ⟨F, hF, _⟩ := exists_lift hp hq f UpperHalfPlane.I b hb
  have hf : IsKQCRS f 1 := (isKQCRS_one_iff f).mpr
    ((analyticHomeomorph_iff_sourceBiholomorphic R.toRiemannAtlas R.toRiemannAtlas f).mp
      (RiemannAnalyticMap.id _))
  obtain ⟨A, hA⟩ := utm_eq_smul_of_isKQC_one F (h23l_lift_isKQC hp hq hf hF)
  have h := s30b_fhl_eq_of_mob f A (fun z => by rw [← hA z]; exact hF z) α
  have he : freeHomotopyLength q ⟨f α.1, α.2.map f.continuous⟩ =
      freeHomotopyLength q α := s30b_fhl_congr q (s30b_fh_of_eq fun _ => rfl)
  exact he.symm.trans h

/-- Passing to the literal mirror complex atlas preserves every actual loop's
full free length on arbitrary genuine models of the two atlases. -/
theorem originalMirror_freeHomotopyLength
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface)
    (C : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    (α : Loop X) :
    freeHomotopyLength C.halfPlaneCover α = freeHomotopyLength B.halfPlaneCover α := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  obtain ⟨Γ, _, hp⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨Γσ, σ, _, _, hσ, hs₁, hs₂⟩ :=
    bsu24_mirror_group (utm_x_isFuchsian hp) (s27g_actsFreely hp)
  have hps := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS B.halfPlaneCover hp σ hσ hs₁ hs₂
  obtain ⟨Δ, _, hq⟩ := C.exists_halfPlaneCover_uniformization
  exact (freeHomotopyLength_uniformization_congr
    (originalMirrorNative R.toSourceClosedRS).toRiemannSurface hps hq α).trans
    (mirror_freeHomotopyLength B.halfPlaneCover σ hσ α)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

/-- Compactness adds no new atlas or marking to an actual QC-marked target. -/
def reflectionClosedTarget (m : ClosedMarked R) : ClosedRiemannSurface m.target.carrier where
  toRiemannSurface := m.target.riemann
  compactSpace := closed_target_compact R m

/-- A genuine model on the original QC target, supplied by its transported genus. -/
def reflectionMarkedModel (m : ClosedMarked R) :
    HyperbolicSurfaceModel (reflectionClosedTarget R m).toRiemannSurface :=
  ((reflectionClosedTarget R m).hyperbolicOfGenusGeTwo (Nat.succ_le_of_lt hg) (by
    obtain ⟨e⟩ := hgenus
    exact ⟨m.marking.symm.trans e⟩)).model

/-- The full length of the same source loop under the unchanged QC marking. -/
def reflectionMarkedLoopLength (α : Loop X) (m : ClosedMarked R) : ℝ≥0∞ :=
  freeHomotopyLength (reflectionMarkedModel R hg hgenus m).halfPlaneCover
    ⟨m.marking α.1, α.2.map m.marking.continuous⟩

theorem reflectionMarkedLoopLength_congr (α : Loop X)
    {m n : ClosedMarked R} (hmn : m.Equivalent n) :
    reflectionMarkedLoopLength R hg hgenus α m =
      reflectionMarkedLoopLength R hg hgenus α n := by
  obtain ⟨f, hf, hhom⟩ := hmn
  have hfA := (analyticHomeomorph_iff_sourceBiholomorphic
    m.target.riemann.toRiemannAtlas n.target.riemann.toRiemannAtlas f).mpr hf
  have he := freeLength_eq_of_analyticHomeomorph _ _
    (reflectionMarkedModel R hg hgenus m) (reflectionMarkedModel R hg hgenus n) f hfA
    ⟨m.marking α.1, α.2.map m.marking.continuous⟩
  exact he.symm.trans (s30b_fhl_congr _ (s30b_fh_of_homotopic hhom α))

/-- The same full source-loop length on the genuine general QC quotient. -/
def reflectionLength (α : Loop X) : ClosedSpace R → ℝ :=
  Quotient.lift (fun m => (reflectionMarkedLoopLength R hg hgenus α m).toReal)
    (fun _ _ h => congrArg ENNReal.toReal (reflectionMarkedLoopLength_congr R hg hgenus α h))

/-- The QC-source equivalence retains the original marked length, despite its
choice of a smooth representative of the same conformal-marking class. -/
theorem reflectionLength_native (α : Loop X) (p : ClosedSpace R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α
      (((closedSourceEquiv R).trans (TeichmullerSpace.qcEquiv R hg hgenus).symm) p) =
        reflectionLength R hg hgenus α p := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.compactSpace
  let Q := TeichmullerSpace.qcEquiv R hg hgenus
  let E := closedSourceEquiv R
  let N := E.trans Q.symm
  obtain ⟨m, hm⟩ := Quotient.exists_rep (N p)
  let mC : ClosedMarked R :=
    { target := Surface.ofRiemannSurface m.surface.toRiemannSurface
      marking := m.marking.toHomeomorph
      qc := m.marking.isQCRS_of_compact m.orientation_preserving }
  have hN : N (mk mC) = TeichmullerSpace.mk m := by
    apply Q.injective
    change Q (Q.symm (E (mk mC))) = Q (TeichmullerSpace.mk m)
    rw [Q.apply_symm_apply]
    rfl
  have hp : p = mk mC := N.injective (hm.symm.trans hN.symm)
  change markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α (N p) =
    reflectionLength R hg hgenus α p
  rw [hp, hN]
  rfl

/-- Reflecting the literal QC target composes the source loop with the same J;
no phase, cuff, or geometric-realization law is used. -/
theorem reflectionLength_reflected (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (α : Loop X) (p : ClosedSpace R) :
    reflectionLength R hg hgenus α (originalTeichmullerReflection R J hJ p) =
      reflectionLength R hg hgenus ⟨J α.1, α.2.map J.continuous⟩ p := by
  refine Quotient.inductionOn p ?_
  intro m
  exact congrArg ENNReal.toReal (originalMirror_freeHomotopyLength
    (reflectionClosedTarget R m) (reflectionMarkedModel R hg hgenus m)
    (reflectionMarkedModel R hg hgenus (originalReflectedClosedMarked R J hJ m))
    ⟨m.marking (J α.1), (α.2.map J.continuous).map m.marking.continuous⟩)

/-- The same native reflection sends the full length of α to the original
full length of Jα, on every actual native marked class. -/
theorem originalNativeReflection_markedGeodesicLength (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (α : Loop X) (q : TeichmullerSpace.{0,0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α
        (originalNativeTeichmullerReflection R hg hgenus J hJ q) =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus
        ⟨J α.1, α.2.map J.continuous⟩ q := by
  let := R.toRiemannAtlas.toChartedSpace
  let N := (closedSourceEquiv R).trans (TeichmullerSpace.qcEquiv R hg hgenus).symm
  change markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α
      (N (originalTeichmullerReflection R J hJ (N.symm q))) = _
  rw [reflectionLength_native R hg hgenus,
    reflectionLength_reflected R hg hgenus,
    ← reflectionLength_native R hg hgenus]
  exact congrArg (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus
    ⟨J α.1, α.2.map J.continuous⟩) (N.apply_symm_apply q)

private theorem markedLength_freeClass_congr {α β : Loop X}
    (h : FreelyHomotopic α β) (t : TeichmullerSpace.{0,0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α t =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus β t := by
  refine Quotient.inductionOn t ?_
  intro m
  exact congrArg ENNReal.toReal (s30b_fhl_congr _
    (s30b_fh_map m.markingMap.continuous h))

/-- Fixing the whole image of an actual simple original geodesic preserves
its marked length, with either orientation of the full traversal allowed. -/
theorem markedGeodesicLength_map_of_fixed_simple_trace
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (c : OriginalClosedGeodesic M)
    (hc : Function.Injective (c.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (htrace : J '' range c.curve = range c.curve)
    (t : TeichmullerSpace.{0,0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus
        ⟨J c.toLoop.1, c.toLoop.2.map J.continuous⟩ t =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus c.toLoop t := by
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨a, ha, hafree⟩ := c.exists_essentialSimpleCircle hc
  let b := a.mapHomeomorph J
  have hb : range b.val = range a.val := by
    change range ((J : X → X) ∘ a.val) = range a.val
    rw [range_comp, ha, htrace]
  have hclass : b.freeClass = a.freeClass := b.freeClass_eq_of_range_eq a hb
  have hlength : markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus
      (circleRepresentativeLoop b.val) t =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus
        (circleRepresentativeLoop a.val) t := by
    rw [← markedLengthSpectrum_apply R (Nat.succ_le_of_lt hg) hgenus t b,
      ← markedLengthSpectrum_apply R (Nat.succ_le_of_lt hg) hgenus t a]
    exact congrArg (fun z => (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus t z : ℝ)) hclass
  have hbloop : FreelyHomotopic (circleRepresentativeLoop b.val)
      ⟨J (circleRepresentativeLoop a.val).1,
        (circleRepresentativeLoop a.val).2.map J.continuous⟩ :=
    s30b_fh_of_eq fun _ => rfl
  have hmap := s30b_fh_trans hbloop (s30b_fh_map J.continuous hafree)
  exact (markedLength_freeClass_congr R hg hgenus hmap t).symm.trans
    (hlength.trans (markedLength_freeClass_congr R hg hgenus hafree t))

/-- The original reflection preserves every fixed simple geodesic's full
marked length, independently of all squared-phase or FN-family assertions. -/
theorem originalNativeReflection_closedGeodesic_length
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (c : OriginalClosedGeodesic M)
    (hc : Function.Injective (c.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (htrace : J '' range c.curve = range c.curve)
    (t : TeichmullerSpace.{0,0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus c.toLoop
        (originalNativeTeichmullerReflection R hg hgenus J hJ t) =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus c.toLoop t :=
  (originalNativeReflection_markedGeodesicLength R hg hgenus J hJ c.toLoop t).trans
    (markedGeodesicLength_map_of_fixed_simple_trace R hg hgenus c hc J htrace t)

/-- Invariance of the cuff lengths reduces the conjunction to the squared BV phase
law. -/
theorem originalFNMarkedReflectionPhaseGeometry_iff_phase
    {e : X ≃ₜ Surfaces.HandlePresentation.PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (hJcuffs : ∀ j, J '' range (D₀.cuff j).curve = range (D₀.cuff j).curve) :
    (∀ A : OriginalFNGeometricFamily hA D₀,
      (∀ m n : MarkedRiemannSurface.{0,0} R, MarkedRiemannSurface.Equivalent m n →
        ∀ j, (A m).1.phase j = (A n).1.phase j) →
      (∀ (m : MarkedRiemannSurface.{0,0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D),
        ∀ j, (A m).1.phase j = D.phase j) →
      let rN := originalNativeTeichmullerReflection R hg hgenus J hJ
      ∀ (q : TeichmullerSpace.{0,0} R) (j : Fin (3 * g - 3)),
        markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff j).toLoop (rN q) =
          markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff j).toLoop q ∧
        (originalFNFamilyPhase hA D₀ A
          ⟨finiteFrickeCoordinates hA (rN q), ⟨rN q, rfl⟩⟩ j) ^ 2 =
          ((originalFNFamilyPhase hA D₀ A
            ⟨finiteFrickeCoordinates hA q, ⟨q, rfl⟩⟩ j) ^ 2)⁻¹) ↔
    ∀ A : OriginalFNGeometricFamily hA D₀,
      (∀ m n : MarkedRiemannSurface.{0,0} R, MarkedRiemannSurface.Equivalent m n →
        ∀ j, (A m).1.phase j = (A n).1.phase j) →
      (∀ (m : MarkedRiemannSurface.{0,0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D),
        ∀ j, (A m).1.phase j = D.phase j) →
      ∀ (q : TeichmullerSpace.{0,0} R) (j : Fin (3 * g - 3)),
        (originalFNFamilyPhase hA D₀ A
          ⟨finiteFrickeCoordinates hA (originalNativeTeichmullerReflection R hg hgenus J hJ q),
            ⟨originalNativeTeichmullerReflection R hg hgenus J hJ q, rfl⟩⟩ j) ^ 2 =
        ((originalFNFamilyPhase hA D₀ A
          ⟨finiteFrickeCoordinates hA q, ⟨q, rfl⟩⟩ j) ^ 2)⁻¹ := by
  constructor
  · intro h A hrep hchoices q j
    exact (h A hrep hchoices q j).2
  · intro h A hrep hchoices
    dsimp only
    intro q j
    exact ⟨originalNativeReflection_closedGeodesic_length R hg hgenus
      (D₀.cuff j) (D₀.simple j) J hJ (hJcuffs j) q, h A hrep hchoices q j⟩

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
