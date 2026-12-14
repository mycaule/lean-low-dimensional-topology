module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter09.AdditionGeometry
public import Mathlib.LinearAlgebra.Matrix.Bilinear

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {R' : RiemannSurface Y}

theorem labels_of_center_outside (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R')
    (f : X → Y) (hf : Function.Injective f) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    {L N M₁ M₂ : HalfPlaneLine} (c : NativeLineChart M₁) (e : NativeLineChart M₂)
    (h₁ : f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M₁)
    (h₂ : f '' projectedCarrier S.halfPlaneCover N = projectedCarrier T.halfPlaneCover M₂)
    {a u v B w z : ℍ} (h : NativeProjectionAt L N a u v)
    (ha : S.halfPlaneCover a ∉
      projectedCarrier S.halfPlaneCover L ∪ projectedCarrier S.halfPlaneCover N)
    (hB : T.halfPlaneCover B = f (S.halfPlaneCover a))
    (hw : w ∈ M₁.carrier ∧ T.halfPlaneCover w = f (S.halfPlaneCover u))
    (hz : z ∈ M₂.carrier ∧ T.halfPlaneCover z = f (S.halfPlaneCover v)) :
    ∃ g k : T.halfPlaneDeckGroup, (deckProjectionMatrix c e g.val k.val (pointColumn B)).det ≠ 0 ∧
      matrixProjectivity (deckProjectionMatrix c e g.val k.val (pointColumn B)) •
        (c.coord w : OnePoint ℝ) = (e.coord z : OnePoint ℝ) := by
  obtain ⟨hu, hv, C, haC, huC, hvC⟩ := h
  have hCa := mem_image_of_mem S.halfPlaneCover haC
  have huL := mem_image_of_mem S.halfPlaneCover hu
  have hvN := mem_image_of_mem S.halfPlaneCover hv
  exact realized_projection_labels S T f hf c e h₁ h₂ (hfull C)
    (fun he => ha (Or.inl (he ▸ hCa))) (fun he => ha (Or.inr (he ▸ hCa))) haC huC hvC
    (fun he => ha (Or.inl (he.symm ▸ huL))) (fun he => ha (Or.inr (he.symm ▸ hvN)))
    hw.1 hz.1 hB hw.2 hz.2

theorem mulVec_of_matrixProjectivity {A : Mat} (hd : A.det ≠ 0) {u w : ℝ}
    (h : matrixProjectivity A • (u : OnePoint ℝ) = (w : OnePoint ℝ)) :
    ∃ s : ℝ, s ≠ 0 ∧ A.mulVec (param u) = s • param w := by
  rw [matrixProjectivity, dite_eq_left hd, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite] at h
  let s := A 1 0*u + A 1 1
  change (if s = 0 then ∞ else (((A 0 0*u+A 0 1)/s : ℝ) : OnePoint ℝ)) = _ at h
  split_ifs at h with hs
  · exact (OnePoint.coe_ne_infty w h.symm).elim
  · have hn := (div_eq_iff hs).mp (OnePoint.coe_injective h)
    refine ⟨s,hs,?_⟩
    funext i
    fin_cases i
    · simpa [mulVec,dotProduct,Fin.sum_univ_two,param,mul_comm w s] using hn
    · simp [s,mulVec,dotProduct,Fin.sum_univ_two,param]

def coupledProjection {K : HalfPlaneLine} (c : NativeLineChart K) (R : Plane →ₗ[ℝ] Mat)
    (H P : Mat) : Line →ₗ[ℝ] Mat :=
  (mulRightLinearMap (Fin 2) ℝ P).comp (R.comp (c.embed.comp H.mulVecLin))

def pencilCoefficients (Q : Line →ₗ[ℝ] Mat) : Mat × Mat := (Q ![1,0], Q ![0,1])

theorem pencilCoefficients_eval (Q : Line →ₗ[ℝ] Mat) (u : ℝ) :
    u • (pencilCoefficients Q).1 + (pencilCoefficients Q).2 = Q (param u) := by
  have he : param u = u • ![1,0] + (![0,1] : Line) := by
    funext i
    fin_cases i <;> simp [param]
  rw [he, map_add, map_smul]
  rfl

def RealizesRealPencil (p : Mat × Mat) (u v w : ℝ) : Prop :=
  let A := u • p.1 + p.2
  A.det ≠ 0 ∧ matrixProjectivity A • (v : OnePoint ℝ) = (w : OnePoint ℝ)

theorem coupledProjection_realizes {K : HalfPlaneLine} (c : NativeLineChart K)
    (R : Plane →ₗ[ℝ] Mat) (H P : Mat) (B : ℍ) (hB : B ∈ K.carrier)
    {u v n w : ℝ} (hH : H.det ≠ 0) (hP : P.det ≠ 0) (hR : (R (pointColumn B)).det ≠ 0)
    (h₀ : matrixProjectivity H • (u : OnePoint ℝ) = (c.coord B : OnePoint ℝ))
    (h₁ : matrixProjectivity P • (v : OnePoint ℝ) = (n : OnePoint ℝ))
    (h₂ : matrixProjectivity (R (pointColumn B)) • (n : OnePoint ℝ) = (w : OnePoint ℝ)) :
    RealizesRealPencil (pencilCoefficients (coupledProjection c R H P)) u v w := by
  obtain ⟨a,ha,hA⟩ := mulVec_of_matrixProjectivity hH h₀
  obtain ⟨b,hb,hB'⟩ := mulVec_of_matrixProjectivity hP h₁
  obtain ⟨d,hd,hD⟩ := mulVec_of_matrixProjectivity hR h₂
  let t := c.read (pointColumn B) 1
  have ht : t ≠ 0 := c.finite B hB
  have hs : c.embed (H.mulVec (param u)) = (a/t) • pointColumn B := by
    rw [hA, map_smul]
    conv_rhs => rw [c.embed_column B hB, smul_smul]
    change a • _ = ((a/t)*t) • _
    rw [div_mul_cancel₀ _ ht]
  let Q := R (pointColumn B)
  have hM : coupledProjection c R H P (param u) = (a/t) • (Q*P) := by
    simp only [coupledProjection, LinearMap.comp_apply, mulRightLinearMap_apply,
      Matrix.mulVecLin_apply]
    rw [hs, map_smul, Matrix.smul_mul]
  dsimp only [RealizesRealPencil]
  rw [pencilCoefficients_eval (coupledProjection c R H P) u, hM]
  have hdet : ((a/t) • (Q*P)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero ha ht)) (mul_ne_zero hR hP)
  refine ⟨hdet, matrixProjectivity_at hdet (mul_ne_zero (div_ne_zero ha ht) (mul_ne_zero hb hd)) ?_⟩
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hB', Matrix.mulVec_smul,
    show Q.mulVec (param n) = d • param w from hD]
  simp only [smul_smul]

theorem generic_addition_pencils (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R')
    (f : X → Y) (hf : Function.Injective f) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    (E : Plane ≃L[ℝ] Plane) (L : HalfPlaneLine) {J : Set ℝ} (A : AdditionGeometry S E L J)
    {M : HalfPlaneLine} (c : NativeLineChart M)
    (hM : f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    (h : ℝ → ℍ) (htrace : ∀ t ∈ J, h t ∈ M.carrier ∧
      T.halfPlaneCover (h t) = f (S.halfPlaneCover (arithmeticPoint E t 0))) :
    ∃ P : Set (Mat × Mat), P.Countable ∧ ∀ a ∈ ball (0 : ℝ) A.ε,
      S.halfPlaneCover (movingCenter E A.x A.n A.m a) ∉
        projectedCarrier S.halfPlaneCover L ∪ projectedCarrier S.halfPlaneCover A.middle →
      ∀ b ∈ ball (0 : ℝ) A.ε, ∃ p ∈ P, RealizesRealPencil p (c.coord (h (A.x+a)))
        (c.coord (h (A.x+b))) (c.coord (h (A.x+(a+b)))) := by
  classical
  let := T.halfPlaneDeckGroup_countable
  obtain ⟨N, hN⟩ := hfull A.middle
  obtain ⟨K, hK⟩ := hfull A.centers
  let d := (exists_nativeLineChart N).some
  let e := (exists_nativeLineChart K).some
  obtain ⟨B,hB⟩ := T.halfPlaneCover_surjective (f (S.halfPlaneCover (arithmeticPoint E A.x A.n)))
  obtain ⟨C,hC⟩ := T.halfPlaneCover_surjective (f (S.halfPlaneCover (arithmeticPoint E A.x A.m)))
  let D := T.halfPlaneDeckGroup × T.halfPlaneDeckGroup
  let H := fun ij : D => deckProjectionMatrix c e ij.1.val ij.2.val (pointColumn B)
  let P := fun ij : D => deckProjectionMatrix c d ij.1.val ij.2.val (pointColumn C)
  let Q := fun ij : D => deckProjectionMatrix d c ij.1.val ij.2.val
  let family := fun p : D × D × D =>
    pencilCoefficients (coupledProjection e (Q p.2.2) (H p.1) (P p.2.1))
  refine ⟨range family,countable_range _,?_⟩
  intro a ha hav b hb
  obtain ⟨xa,xb,xab⟩ := A.inside a ha b hb
  have hparam := A.parameter a ha
  have hout := A.outward b hb
  have hback := A.back a ha b hb
  have hKq : f (S.halfPlaneCover (movingCenter E A.x A.n A.m a)) ∈
      projectedCarrier T.halfPlaneCover K := by
    rw [← hK]
    exact mem_image_of_mem f (mem_image_of_mem S.halfPlaneCover hparam.2.1)
  have hNp : f (S.halfPlaneCover (middlePoint E A.x A.n A.m b)) ∈
      projectedCarrier T.halfPlaneCover N := by
    rw [← hN]
    exact mem_image_of_mem f (mem_image_of_mem S.halfPlaneCover hout.2.1)
  obtain ⟨q,hq,hqπ⟩ := hKq
  obtain ⟨p,hp,hpπ⟩ := hNp
  obtain ⟨g₀,k₀,hd₀,h₀⟩ := labels_of_center_outside S T f hf hfull c e hM hK hparam
    A.parameter_outside hB (htrace _ xa) ⟨hq,hqπ⟩
  obtain ⟨g₁,k₁,hd₁,h₁⟩ := labels_of_center_outside S T f hf hfull c d hM hN hout
    A.fixed_outside hC (htrace _ xb) ⟨hp,hpπ⟩
  have hav' : S.halfPlaneCover (movingCenter E A.x A.n A.m a) ∉
      projectedCarrier S.halfPlaneCover A.middle ∪ projectedCarrier S.halfPlaneCover L :=
    fun hmem => hav (Or.symm hmem)
  obtain ⟨g₂,k₂,hd₂,h₂⟩ := labels_of_center_outside S T f hf hfull d c hN hM hback
    hav' hqπ ⟨hp,hpπ⟩ (htrace _ xab)
  let tag : D × D × D := ((g₀,k₀),(g₁,k₁),(g₂,k₂))
  exact ⟨family tag, ⟨tag,rfl⟩, coupledProjection_realizes e (Q (g₂,k₂)) (H (g₀,k₀))
    (P (g₁,k₁)) q hq hd₀ hd₁ hd₂ h₀ h₁ h₂⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
