import HigherReconstruction.PaperJoins.Sec051NativeOuterWordDescent
import HigherReconstruction.PaperJoins.Sec051OriginalFullStableCoefficient
import HigherReconstruction.PaperJoins.Sec051NativeCOSWordActions

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open FiniteQuotient FiniteQuotient.Standard
open OriginalColumnRowPC OriginalStableCoefficientPC
open HigherReconstruction.OriginalSyzygyQuotientPC OriginalFullMixedPC
open scoped TensorProduct
universe u

section OwnerValues
variable {K L : Type u} [Field K] [Ring L] [Algebra K L] (V : HAdjoin.Data K L)

/-- Evaluate both native actions at the quotient coordinate before specializing
the owner. This equation is definitional, not a proof argument at every R,M. -/
theorem kernelPairValue (a b : L) (m : LinearMap.ker (balanced V).bd) :
    (kernelL V a (kernelR V b m)).val =
      wordLeft V.words a (wordRight V.words b m.val) := rfl
end OwnerValues

private theorem tensorPairValue (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    (a b : Module.End R M) (m : LinearMap.ker (E R M M)) :
    (actionTensor R M a b m).val = TensorProduct.map a (pre R M b) m.val := rfl

variable (K R M : Type u) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

private abbrev DataRM := (Standard.C R M).data K

private def renameKernel :
    LinearMap.ker ((tensorEvaluation R M).restrictScalars K) ≃ₗ[K] LinearMap.ker (E R M M) where
  toFun z := ⟨z.val, by
    change E R M M z.val = 0
    rw [← originalEvaluation_eq R M]
    exact z.property⟩
  invFun z := ⟨z.val, by
    change tensorEvaluation R M z.val = 0
    rw [originalEvaluation_eq R M]
    exact z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def originalWordTensor : LinearMap.ker (balanced (DataRM K R M)).bd ≃ₗ[K] LinearMap.ker (E R M M) :=
  (OriginalKernelEquivalencePC.kernelEquiv K R M).trans (renameKernel K R M)

theorem originalWordTensor_val (m : LinearMap.ker (balanced (DataRM K R M)).bd) :
    (originalWordTensor K R M m).val = originalColumnRow K R M m.val := rfl

theorem originalWordTensor_pair (a b : Module.End R M) (m : LinearMap.ker (balanced (DataRM K R M)).bd) :
    originalWordTensor K R M (kernelL (DataRM K R M) (Standard.push a)
      (kernelR (DataRM K R M) (Standard.push b) m)) =
        actionTensor R M a b (originalWordTensor K R M m) := by
  let m' := kernelL (DataRM K R M) (Standard.push a) (kernelR (DataRM K R M) (Standard.push b) m)
  have rep : m'.val = wordLeft (wordsPC K R M) (Standard.push a)
      (wordRight (wordsPC K R M) (Standard.push b) m.val) :=
    kernelPairValue (DataRM K R M) (Standard.push a) (Standard.push b) m
  have core := (originalWordTensor_val K R M m').trans
    ((congrArg (originalColumnRow K R M) rep).trans (originalColumnRow_outer K R M a b m.val))
  have tail := (congrArg (TensorProduct.map a (pre R M b)) (originalWordTensor_val K R M m).symm).trans
    (tensorPairValue R M a b (originalWordTensor K R M m)).symm
  exact Subtype.ext (core.trans tail)

#print axioms kernelPairValue
#print axioms originalWordTensor_pair
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
end
