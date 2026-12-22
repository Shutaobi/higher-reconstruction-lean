import HigherReconstruction.DiagonalBRTVOriginalCompletedCoefficientRegularOrder21
import HigherReconstruction.PeifferJetBasis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! First finite-jet reduction for the original completed-coefficient
comparison. Tensoring the actual source cut with B gives the actual
target cut. The read is on the original total-degree jet coefficients,
not on an extra free-basis assumption or a coordinate-box quotient. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open scoped TensorProduct

private theorem tensorQuotientInclude_ker_surj21 {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (J : Ideal A) :
    let f : B →ₐ[B] B ⊗[A] (A ⧸ J) := Algebra.TensorProduct.includeLeft
    RingHom.ker (f : B →+* B ⊗[A] (A ⧸ J)) = Ideal.map (algebraMap A B) J ∧
      Function.Surjective f := by
  let f : B →ₐ[B] B ⊗[A] (A ⧸ J) := Algebra.TensorProduct.includeLeft
  let q : A →ₐ[A] A ⧸ J := Ideal.Quotient.mkₐ A J
  let d : B ⊗[A] A →ₐ[A] B ⊗[A] (A ⧸ J) :=
    Algebra.TensorProduct.map (AlgHom.id A B) q
  let e := (Algebra.TensorProduct.rid A A B).toRingEquiv
  let i : A →ₐ[A] B ⊗[A] A := Algebra.TensorProduct.includeRight
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hc : (f : B →+* B ⊗[A] (A ⧸ J)) =
      (d : B ⊗[A] A →+* B ⊗[A] (A ⧸ J)).comp (e.symm : B →+* B ⊗[A] A) := by
    apply RingHom.ext
    intro b
    change b ⊗ₜ[A] (1 : A ⧸ J) = d ((Algebra.TensorProduct.rid A A B).symm b)
    simp only [Algebra.TensorProduct.rid_symm_apply,d,Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply,map_one]
  have hK : RingHom.ker (d : B ⊗[A] A →+* B ⊗[A] (A ⧸ J)) =
      J.map (i : A →+* B ⊗[A] A) := by
    have hk : RingHom.ker (q : A →+* A ⧸ J) = J := Ideal.mk_ker
    exact (Algebra.TensorProduct.lTensor_ker (A:=B) q hq).trans
      (congrArg (Ideal.map (i : A →+* B ⊗[A] A)) hk)
  have hI : (e : B ⊗[A] A →+* B).comp (i : A →+* B ⊗[A] A) = algebraMap A B := by
    apply RingHom.ext
    intro a
    change Algebra.TensorProduct.rid A A B ((1 : B) ⊗ₜ[A] a) = algebraMap A B a
    rw [Algebra.TensorProduct.rid_tmul,Algebra.smul_def,mul_one]
  refine ⟨?_,?_⟩
  · calc
      RingHom.ker (f : B →+* B ⊗[A] (A ⧸ J)) =
          (RingHom.ker (d : B ⊗[A] A →+* B ⊗[A] (A ⧸ J))).comap (e.symm : B →+* B ⊗[A] A) := by
        rw [hc,RingHom.comap_ker]
      _ = (RingHom.ker (d : B ⊗[A] A →+* B ⊗[A] (A ⧸ J))).map (e : B ⊗[A] A →+* B) :=
        Ideal.comap_symm e
      _ = _ := by rw [hK,Ideal.map_map,hI]
  · have hd : Function.Surjective d :=
      LinearMap.lTensor_surjective B (show Function.Surjective q.toLinearMap from hq)
    intro z
    obtain ⟨x,hx⟩ := hd z
    refine ⟨e x,?_⟩
    have h := DFunLike.congr_fun hc (e x)
    change f (e x) = d (e.symm (e x)) at h
    exact h.trans ((congrArg d (e.symm_apply_apply x)).trans hx)

open FormalDiagonalHessian
open ContactFormal.Adic (cut)
open ContactFormal.Series (coordIdeal)
open ContactDescent.Disk (Layer coeffs coeffs_cut entry)
universe u v w
variable (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K] [Algebra k K] [Fintype I]

def originalCompletedTensorJetReduction21 (n : ℕ) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    (P K I ⊗[P k I] Layer k I n) ≃ₐ[P K I] Layer K I n := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  let J : Ideal (P k I) := (coordIdeal k I)^n
  let f : P K I →ₐ[P K I] P K I ⊗[P k I] Layer k I n := Algebra.TensorProduct.includeLeft
  have h := tensorQuotientInclude_ker_surj21 (B:=P K I) J
  have he : RingHom.ker (f : P K I →+* P K I ⊗[P k I] Layer k I n) = (coordIdeal K I)^n :=
    h.1.trans (originalCompletedCoefficientMap_contactJetPower21 k K I n)
  exact (Ideal.quotientKerAlgEquivOfSurjective h.2).symm.trans
    (Ideal.quotientEquivAlgOfEq (P K I) he)

theorem originalCompletedTensorJetReduction_tmul_cut21 (n : ℕ) (b : P K I) (a : P k I) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    originalCompletedTensorJetReduction21 k K I n
      (b ⊗ₜ[P k I] cut (k:=k) (coordIdeal k I) n a) =
      cut (k:=K) (coordIdeal K I) n (originalCompletedCoefficientMap21 k K I a * b) := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  let E := originalCompletedTensorJetReduction21 k K I n
  have hu : E.symm (cut (k:=K) (coordIdeal K I) n (originalCompletedCoefficientMap21 k K I a * b)) =
      (originalCompletedCoefficientMap21 k K I a * b) ⊗ₜ[P k I] (1 : Layer k I n) := rfl
  have hA : a • (1 : Layer k I n) = cut (k:=k) (coordIdeal k I) n a := by
    simpa only [Algebra.smul_def,mul_one] using
      (rfl : algebraMap (P k I) (Layer k I n) a = cut (k:=k) (coordIdeal k I) n a)
  apply E.symm.injective
  change E.symm (E (b ⊗ₜ[P k I] cut (k:=k) (coordIdeal k I) n a)) = _
  rw [E.symm_apply_apply,hu]
  calc
    _ = b ⊗ₜ[P k I] (a • (1 : Layer k I n)) :=
      congrArg (fun x : Layer k I n => b ⊗ₜ[P k I] x) hA.symm
    _ = (a • b) ⊗ₜ[P k I] (1 : Layer k I n) := (TensorProduct.smul_tmul a b (1 : Layer k I n)).symm
    _ = _ := congrArg (fun c : P K I => c ⊗ₜ[P k I] (1 : Layer k I n))
      (originalCompletedCoefficientAlgebra_smul21 k K I a b)

variable [DecidableEq I]

theorem originalCompletedTensorJetReduction_coeffs21 (n : ℕ) (b : P K I) (a : P k I) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    coeffs K I n (originalCompletedTensorJetReduction21 k K I n
      (b ⊗ₜ[P k I] cut (k:=k) (coordIdeal k I) n a)) =
      entry n (originalCompletedCoefficientMap21 k K I a * b) := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  rw [originalCompletedTensorJetReduction_tmul_cut21,coeffs_cut]

#print axioms originalCompletedTensorJetReduction21
#print axioms originalCompletedTensorJetReduction_tmul_cut21
#print axioms originalCompletedTensorJetReduction_coeffs21

end HigherReconstruction.PointRecovery.Morita.Z2
end
