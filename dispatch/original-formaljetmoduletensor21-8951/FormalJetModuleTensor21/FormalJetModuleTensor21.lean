import HigherReconstruction.FormalJetBaseChange

/-! At the actual total-degree jet, the verified coefficient ring
isomorphism induces the corresponding tensor product of a module over
that jet. The jet module action is the original quotient action; flatness
of completed coefficients and support of any cohomology are separate. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open scoped TensorProduct
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {J : Type w} [Fintype J] [DecidableEq J]

def originalJetAlgebra21 (n : ℕ) : Algebra (Layer k J n) (Layer K J n) :=
  (extendAlg (k:=k) (K:=K) (J:=J) n).toRingHom.toAlgebra

attribute [local instance] originalJetAlgebra21

/-- The existing jet isomorphism, with the original jet algebra acting
on both sides. On the source jet tensor it acts on the first factor. -/
def originalJetCoefficientLinear21 (n : ℕ) :
    (Layer k J n ⊗[k] K) ≃ₗ[Layer k J n] Layer K J n := by
  let e : (Layer k J n ⊗[k] K) ≃+* Layer K J n :=
    (Algebra.TensorProduct.comm k (Layer k J n) K).toRingEquiv.trans
      (jetIso (k:=k) (K:=K) (J:=J) n).toRingEquiv
  refine { toEquiv := e.toEquiv
           map_add' := fun (x y : Layer k J n ⊗[k] K) => e.map_add' x y
           map_smul' := ?_ }
  intro a x
  change e (a • x) = a • e x
  rw [Algebra.smul_def a x, Algebra.smul_def a (e x), map_mul]
  have h :
      e (algebraMap (Layer k J n) (Layer k J n ⊗[k] K) a) =
        algebraMap (Layer k J n) (Layer K J n) a := by
    change theta (k:=k) (K:=K) (J:=J) n ((1 : K) ⊗ₜ[k] a) =
      extend (algebraMap k K) J n a
    rw [theta_tmul,one_smul]
  rw [h]

theorem originalJetCoefficientLinear_tmul21 (n : ℕ) (a : Layer k J n) (b : K) :
    originalJetCoefficientLinear21 (k:=k) (K:=K) (J:=J) n (a ⊗ₜ[k] b) =
      b • extend (algebraMap k K) J n a := by
  change theta (k:=k) (K:=K) (J:=J) n (b ⊗ₜ[k] a) = _
  exact theta_tmul n b a

variable (n : ℕ) (M : Type z) [AddCommGroup M] [Module (Layer k J n) M]
  [Module k M] [IsScalarTower k (Layer k J n) M]

/-- Tensor over the same finite jet, with the module written first.
The comparison is recorded as k-linear, not as a choice of K-action. -/
def originalJetModuleTensor21 :
    (M ⊗[Layer k J n] Layer K J n) ≃ₗ[k] (K ⊗[k] M) :=
  (((TensorProduct.congr (LinearEquiv.refl (Layer k J n) M)
    (originalJetCoefficientLinear21 (k:=k) (K:=K) (J:=J) n).symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k (Layer k J n) (Layer k J n) M K)
    ).restrictScalars k).trans (TensorProduct.comm k M K)

theorem originalJetModuleTensor_tmul21 (m : M) (a : Layer k J n) (b : K) :
    originalJetModuleTensor21 (k:=k) (K:=K) (J:=J) n M
      (m ⊗ₜ[Layer k J n] (b • extend (algebraMap k K) J n a)) =
    b ⊗ₜ[k] (a • m) := by
  have h :
      (originalJetCoefficientLinear21 (k:=k) (K:=K) (J:=J) n).symm
        (b • extend (algebraMap k K) J n a) = a ⊗ₜ[k] b :=
    (originalJetCoefficientLinear21 (k:=k) (K:=K) (J:=J) n).symm_apply_eq.mpr
      (originalJetCoefficientLinear_tmul21 n a b).symm
  change TensorProduct.comm k M K
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k (Layer k J n) (Layer k J n) M K
      (TensorProduct.congr (LinearEquiv.refl (Layer k J n) M)
        (originalJetCoefficientLinear21 (k:=k) (K:=K) (J:=J) n).symm
        (m ⊗ₜ[Layer k J n] (b • extend (algebraMap k K) J n a)))) = _
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,h,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,TensorProduct.comm_tmul]

#print axioms originalJetCoefficientLinear21
#print axioms originalJetCoefficientLinear_tmul21
#print axioms originalJetModuleTensor21
#print axioms originalJetModuleTensor_tmul21

end HigherReconstruction.ContactDescent.Disk
end
