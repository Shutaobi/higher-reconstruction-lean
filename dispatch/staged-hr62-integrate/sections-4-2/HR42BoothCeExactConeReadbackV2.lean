import HigherReconstruction.HR42BoothCePrependContraction
import HigherReconstruction.PCWordDiff

/-! Exact sign tests on the ordinary bar-cone representatives. The
retained Ae and its augmentation have sign +; on positive cone terms
the standard cone differential and the transported h both get a minus.
The two signs are read directly in the original quotient, not in a new
cohomology model. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ)

theorem boothCeStandardConeAug_word (x : Term k R (N R X) 1) :
    X.i (D k R (N R X) 0 x).val = X.d (enc R X 1 x) :=
  (enc_zero R X (D k R (N R X) 0 x)).symm.trans (d_enc R X 0 x).symm

theorem boothCeStandardConeInitialH_word (hc : Function.Bijective (scalar R X)) (x : N R X) :
    enc R X 1 (eL R X ⊗ₜ[k] boothCeColumnScalarRead R X hc x) = X.hc * X.i x.val := by
  change enc R X 1 (boothCePrepend R X hc 0 x) = X.hc * X.i x.val
  exact (boothCePrepend_read R X hc 0 x).trans
    (congrArg (fun z : X.Q => X.hc * z) (enc_zero R X x))

theorem boothCeStandardConePositiveD_word (n : ℕ) (x : Term k R (N R X) (n+1+1)) :
    (CompletedBarUnitInsertion.sign k n) • enc R X (n+1) (-D k R (N R X) (n+1) x) =
      X.d ((CompletedBarUnitInsertion.sign k (n+1)) • enc R X (n+1+1) x) := by
  simp only [map_neg, map_smul, d_enc, CompletedBarUnitInsertion.sign_succ, smul_neg]
  let a : k := CompletedBarUnitInsertion.sign k n
  let z : X.Q := enc R X (n+1) (D k R (N R X) (n+1) x)
  change -(a • z) = (-a) • z
  exact (neg_smul a z).symm

theorem boothCeStandardConePositiveH_word (hc : Function.Bijective (scalar R X))
    (n : ℕ) (x : Term k R (N R X) (n+1)) :
    (CompletedBarUnitInsertion.sign k (n+1)) • enc R X (n+1+1) (-boothCePrepend R X hc (n+1) x) =
      X.hc * ((CompletedBarUnitInsertion.sign k n) • enc R X (n+1) x) := by
  simp only [map_neg, boothCePrepend_read, CompletedBarUnitInsertion.sign_succ,
    neg_smul, smul_neg, neg_neg, mul_smul_comm]

#print axioms boothCeStandardConeAug_word
#print axioms boothCeStandardConeInitialH_word
#print axioms boothCeStandardConePositiveD_word
#print axioms boothCeStandardConePositiveH_word
end HigherReconstruction.PCTensor.Words
end
