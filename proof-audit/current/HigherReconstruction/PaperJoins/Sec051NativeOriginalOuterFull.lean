import HigherReconstruction.PaperJoins.Sec051NativeOuterKernel
import HigherReconstruction.PaperJoins.Sec051NativeCOSWordActions

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open FiniteQuotient FiniteQuotient.Standard
open HigherReconstruction.ActualMixedDescentPC OriginalFullMixedPC
open HigherReconstruction.OriginalSyzygyQuotientPC
universe u

section OwnerMark
variable {K L : Type u} [Field K] [Ring L] [Algebra K L] (V : HAdjoin.Data K L)

/-- The actual ordinary projection, not a new labeling or a condition on a. -/
def wordH0Quotient : L →ₐ[K] V.words.fragment.H0 := V.words.fragment.q

/-- The original H⁰ class whose image is q(a). -/
def actualZeroMark (a : L) : HHPrimitive.COS.H (full V) 0 :=
  (fullH0 V).symm (wordH0Quotient V a)

theorem actualZeroMark_read (a : L) :
    fullH0 V (actualZeroMark V a) = wordH0Quotient V a :=
  (fullH0 V).apply_symm_apply (wordH0Quotient V a)

theorem originalMarks_both (a b : L) (m : LinearMap.ker (balanced V).bd) :
    cosLeft (full V) (actualZeroMark V a)
        (cosRight (full V) (actualZeroMark V b) (fullHminus V m)) =
      fullHminus V (kernelL V a (kernelR V b m)) :=
  (congrArg (fun z => cosLeft (full V) (actualZeroMark V a) z) (fullMarkedRight_all V b m)).trans
    (fullMarkedLeft_all V a (kernelR V b m))
end OwnerMark

variable (K R M : Type u) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

private abbrev StdData := (Standard.C R M).data K

def originalFullTensor :
    HHPrimitive.COS.H (full (StdData K R M)) (-1) ≃ₗ[K] LinearMap.ker (E R M M) :=
  (fullHminus (StdData K R M)).symm.trans (originalWordTensor K R M)

theorem originalFullTensor_word (m : LinearMap.ker (balanced (StdData K R M)).bd) :
    originalFullTensor K R M (fullHminus (StdData K R M) m) = originalWordTensor K R M m :=
  congrArg (originalWordTensor K R M) ((fullHminus (StdData K R M)).symm_apply_apply m)

theorem originalFullTensor_pair (a b : Module.End R M)
    (z : HHPrimitive.COS.H (full (StdData K R M)) (-1)) :
    originalFullTensor K R M
      (cosLeft (full (StdData K R M)) (actualZeroMark (StdData K R M) (Standard.push a))
        (cosRight (full (StdData K R M)) (actualZeroMark (StdData K R M) (Standard.push b)) z)) =
      actionTensor R M a b (originalFullTensor K R M z) := by
  obtain ⟨m,rfl⟩ := (fullHminus (StdData K R M)).surjective z
  have h := congrArg (originalFullTensor K R M)
    (originalMarks_both (StdData K R M) (Standard.push a) (Standard.push b) m)
  exact h.trans ((originalFullTensor_word K R M _).trans
    ((originalWordTensor_pair K R M a b m).trans
      (congrArg (actionTensor R M a b) (originalFullTensor_word K R M m).symm)))

#print axioms actualZeroMark_read
#print axioms originalMarks_both
#print axioms originalFullTensor_pair
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
end
