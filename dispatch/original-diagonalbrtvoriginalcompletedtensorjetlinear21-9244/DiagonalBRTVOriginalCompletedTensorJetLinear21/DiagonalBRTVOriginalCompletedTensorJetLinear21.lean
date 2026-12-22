import HigherReconstruction.DiagonalBRTVOriginalCompletedTensorJetReduction21
import HigherReconstruction.FormalJetModuleTensor21

/-! The right-exact completed-ring jet equivalence respects exactly
the source jet action already used by FormalJetModuleTensor21. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open ContactFormal.Adic (cut)
open ContactFormal.Series (coordIdeal)
open ContactDescent (cut_surjective)
open ContactDescent.Disk
open scoped TensorProduct
universe u v w
variable (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K]
  [Algebra k K] [Fintype I] [DecidableEq I]

attribute [local instance] originalJetAlgebra21

def originalCompletedTensorJetLinear21 (n : ℕ) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    (Layer k I n ⊗[P k I] P K I) ≃ₗ[Layer k I n] Layer K I n := by
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  let E := originalCompletedTensorJetReduction21 k K I n
  let e : (Layer k I n ⊗[P k I] P K I) ≃+* Layer K I n :=
    (Algebra.TensorProduct.comm (P k I) (Layer k I n) (P K I)).toRingEquiv.trans
      E.toRingEquiv
  refine { toEquiv := e.toEquiv
           map_add' := fun (x y : Layer k I n ⊗[P k I] P K I) => e.map_add' x y
           map_smul' := ?_ }
  intro j x
  change e (j • x) = j • e x
  rw [Algebra.smul_def j x, Algebra.smul_def j (e x),map_mul]
  have h :
      e (algebraMap (Layer k I n) (Layer k I n ⊗[P k I] P K I) j) =
        algebraMap (Layer k I n) (Layer K I n) j := by
    obtain ⟨a,rfl⟩ := cut_surjective (k:=k) (n:=n) (coordIdeal k I) j
    change E ((1 : P K I) ⊗ₜ[P k I] cut (k:=k) (coordIdeal k I) n a) =
      extend (algebraMap k K) I n (cut (k:=k) (coordIdeal k I) n a)
    calc
      _ = cut (k:=K) (coordIdeal K I) n (originalCompletedCoefficientMap21 k K I a * 1) :=
        originalCompletedTensorJetReduction_tmul_cut21 k K I n 1 a
      _ = cut (k:=K) (coordIdeal K I) n (originalCompletedCoefficientMap21 k K I a) :=
        congrArg (cut (k:=K) (coordIdeal K I) n) (mul_one _)
      _ = _ := (extend_cut (n:=n) (algebraMap k K) a).symm
  rw [h]

theorem originalCompletedTensorJetLinear_tmul21 (n : ℕ) (j : Layer k I n) (b : P K I) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    originalCompletedTensorJetLinear21 k K I n (j ⊗ₜ[P k I] b) =
      originalCompletedTensorJetReduction21 k K I n (b ⊗ₜ[P k I] j) := rfl

#print axioms originalCompletedTensorJetLinear21
#print axioms originalCompletedTensorJetLinear_tmul21
end HigherReconstruction.PointRecovery.Morita.Z2
end
