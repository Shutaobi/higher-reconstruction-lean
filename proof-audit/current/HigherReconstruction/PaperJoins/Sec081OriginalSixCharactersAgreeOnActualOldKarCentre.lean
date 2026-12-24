import HigherReconstruction.PaperJoins.Sec081OriginalZeroCartanTwoVertexTreeExtensions

/-! On the original zero-Cartan specialization of the SAME marked Kar
presentation (not on the completed fibre): the six tagged vertex
characters coincide on every central element, including arbitrary coefficient
scalars. The nonsplit extension for each connected tree edge detects the
equality. No nilpotence, McKay model, centre presentation or root choice. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer Moment.Transfer.Extending
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable {K R D : Type u} [Field K] [CommRing R] [Ring D] [Algebra R K] [Algebra R D]
  {b : Weyl.Vec R}

private def sectionAtOriginalLetter81 (T : Extended b D) : OldKarLink81 → D
  | .inr a => T.X a | .inl false => T.U | .inl true => T.Z

attribute [local instance] oldTriBase81
local instance oldTriTower81 : IsScalarTower R K (oldUpperTri81 K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private theorem genuineCentresOnTheTwoEndsOfAnyNamedArrow81
    (T : Extended b D) (univ : Extending.Universal T) (origin : ∀ j, algebraMap R K (b j)=0)
    (χ : (Option Moment.V) → (K ⊗[R] D) →ₐ[K] K)
    (eχ : ∀ v j, χ v ((1:K) ⊗ₜ[R] T.E j)=if j=v then 1 else 0)
    (aχ : ∀ v l, χ v ((1:K) ⊗ₜ[R] (sectionAtOriginalLetter81 T l))=0)
    (l : OldKarLink81) (z : K ⊗[R] D) (hz : ∀ x, z*x=x*z) :
    χ (oldFrom81 l) z = χ (oldTo81 l) z := by
  let U := oldUpperTri81 K
  let H := actualTwoVertexExtension81 b origin l
  obtain ⟨f,hf,_⟩ := univ H
  let F : K ⊗[R] D →ₐ[K] oldUpperTri81 K := Algebra.TensorProduct.lift (Algebra.ofId K U) f
    (fun a x => Algebra.commutes a (f x))
  let ι : D →ₐ[R] K ⊗[R] D := Algebra.TensorProduct.includeRight
  have pure (x : D) : F ((1:K) ⊗ₜ[R] x)=f x := by
    change (algebraMap K U 1)*f x=f x
    rw [map_one,one_mul]
  have arr (a : OldKarLink81) : f (sectionAtOriginalLetter81 T a) = oldTestArrow81 l a := by
    rcases a with w|e
    · cases w
      · exact hf.2.2.1
      · exact hf.2.2.2
    · exact hf.2.1 e
  let endpoint := ![oldFrom81 l,oldTo81 l]
  have agreement (p : Fin 2) : (oldDiagonal81 p).comp F = χ (endpoint p) := by
    let g := (oldDiagonal81 p).comp F
    let h := χ (endpoint p)
    have vertex (j : Option Moment.V) : g (ι (T.E j)) = h (ι (T.E j)) := by
      change oldDiagonal81 p (F ((1:K) ⊗ₜ[R] T.E j)) = χ (endpoint p) ((1:K) ⊗ₜ[R] T.E j)
      rw [pure,hf.1 j,eχ]
      fin_cases p <;> rfl
    have letter (a : OldKarLink81) : g (ι (sectionAtOriginalLetter81 T a))=h (ι (sectionAtOriginalLetter81 T a)) := by
      change oldDiagonal81 p (F ((1:K) ⊗ₜ[R] sectionAtOriginalLetter81 T a)) =
        χ (endpoint p) ((1:K) ⊗ₜ[R] sectionAtOriginalLetter81 T a)
      rw [pure,arr,aχ]
      by_cases eq : a=l
      · rw [oldTestArrow81,if_pos eq]; fin_cases p <;> rfl
      · rw [oldTestArrow81,if_neg eq,map_zero]
    have raw : g.toRingHom.comp ι.toRingHom = h.toRingHom.comp ι.toRingHom :=
      BarRead.originalRawRingMapsAgreeOnMarkedCartan81 T univ _ _
        (fun r => by
          change g (ι (algebraMap R D r))=h (ι (algebraMap R D r))
          rw [ι.commutes,IsScalarTower.algebraMap_apply R K (K ⊗[R] D),g.commutes,h.commutes])
        vertex (fun a => letter (.inr a)) (letter (.inl false)) (letter (.inl true))
    apply AlgHom.ext; intro v
    change g v = h v
    induction v using TensorProduct.induction_on with
    | zero => exact (map_zero g).trans (map_zero h).symm
    | tmul k x =>
      have v (k : K) : g (k ⊗ₜ[R] (1:D))=h (k ⊗ₜ[R] (1:D)) := (g.commutes k).trans (h.commutes k).symm
      have w (x : D) : g ((1:K) ⊗ₜ[R] x)=h ((1:K) ⊗ₜ[R] x) := DFunLike.congr_fun raw x
      have t : k ⊗ₜ[R] x=(k ⊗ₜ[R] (1:D))*((1:K) ⊗ₜ[R] x) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [t,map_mul,map_mul,v,w]
    | add a c ha hc => rw [map_add,map_add,ha,hc]
  have cen := congrArg F (hz ((1:K) ⊗ₜ[R] sectionAtOriginalLetter81 T l))
  simp only [map_mul,pure,arr,oldTestArrow81] at cen
  calc
    χ (oldFrom81 l) z = oldDiagonal81 0 (F z) := (DFunLike.congr_fun (agreement 0) z).symm
    _ = oldDiagonal81 1 (F z) := oldArrowForcesEqual81 _ cen
    _ = χ (oldTo81 l) z := DFunLike.congr_fun (agreement 1) z

variable {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Cartan K) K]

theorem originalSixClosedKarCharactersHaveOneCommonCentre81
    (T : Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ) (univ : Extending.Universal T)
    (origin : ∀ j : Fin 5, algebraMap (Cartan K) K (MvPolynomial.X j)=0) :
    ∃ χ : (Option Moment.V) → (K ⊗[Cartan K] Γ) →ₐ[K] K,
      (∀ v j, χ v ((1:K) ⊗ₜ[Cartan K] T.E j)=if j=v then 1 else 0) ∧
      (∀ v a, χ v ((1:K) ⊗ₜ[Cartan K] sectionAtOriginalLetter81 T a)=0) ∧
      ∀ z : K ⊗[Cartan K] Γ, (∀ x, z*x=x*z) → ∀ v, χ v z=χ none z := by
  obtain ⟨χ,hE,hX,hUZ,_⟩ := originalClosedVertexCharacters22 T univ origin
  have hx (v : Option Moment.V) (a : OldKarLink81) :
      χ v ((1:K) ⊗ₜ[Cartan K] sectionAtOriginalLetter81 T a)=0 := by
    rcases a with k|e
    · cases k
      · exact (hUZ v).1
      · exact (hUZ v).2
    · exact hX v e
  refine ⟨χ,hE,hx,?_⟩
  intro z hcen v
  have hc := genuineCentresOnTheTwoEndsOfAnyNamedArrow81 T univ origin χ hE hx
  have h1 : χ none z=χ (some 1) z := hc (.inl false) z hcen
  have h0 : χ (some 0) z=χ (some 1) z := hc (.inr .u₁) z hcen
  have h2 : χ (some 1) z=χ (some 2) z := hc (.inr .u₂) z hcen
  have hp : χ (some 2) z=χ (some 3) z := hc (.inr .plus) z hcen
  have hn : χ (some 2) z=χ (some 4) z := hc (.inr .minus) z hcen
  rcases v with _ | v
  · rfl
  · fin_cases v
    · exact h0.trans h1.symm
    · exact h1.symm
    · exact h2.symm.trans h1.symm
    · exact hp.symm.trans (h2.symm.trans h1.symm)
    · exact hn.symm.trans (h2.symm.trans h1.symm)

#print axioms originalSixClosedKarCharactersHaveOneCommonCentre81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
end
