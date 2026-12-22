import D5ActualInjectiveColumnFirstCokernelKernel
import D5ActualNamedOldClosureIndependentCartan
import D5ActualMeetEndModuleSheaf
import D5ActualNamedOldClosureSameChosenModule

/-! The actual kernel and cokernel statements needed at the start of
the chosen injective column of the original End sheaf. These are in
the ordinary sheaf module category; they are not right exactness
after evaluation or a derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalOldSameUEnd_firstColumnCofork_isColimit
    (P : NativeActualModuleInjectiveCokernelColumn
      (nativeActualMeetEndModuleSheaf ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U))) :
    IsColimit (CokernelCofork.ofπ (cokernel.π P.1.f) (cokernel.condition P.1.f)) :=
  cokernelIsCokernel P.1.f

def nativeD5OriginalOldSameUEnd_firstColumnFork_isLimit
    (P : NativeActualModuleInjectiveCokernelColumn
      (nativeActualMeetEndModuleSheaf ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U))) :
    IsLimit (KernelFork.ofι P.1.f (cokernel.condition P.1.f)) := by
  letI : Mono P.1.f := P.1.mono
  let S : CokernelCofork P.1.f := CokernelCofork.ofπ (cokernel.π P.1.f) (cokernel.condition P.1.f)
  have hS : IsColimit S := nativeD5OriginalOldSameUEnd_firstColumnCofork_isColimit K U P
  exact Abelian.monoIsKernelOfCokernel S hS

def nativeD5OriginalOldSameUEnd_firstCokernelOnDOne_isLimit
    (P : NativeActualModuleInjectiveCokernelColumn
      (nativeActualMeetEndModuleSheaf ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U))) :
    IsLimit (KernelFork.ofι P.2.1.f P.firstCokernel_comp_d₁_zero) := by
  letI : Mono P.2.1.f := P.2.1.mono
  letI : Mono P.2.2.f := P.2.2.mono
  let S : CokernelCofork P.2.1.f :=
    CokernelCofork.ofπ (cokernel.π P.2.1.f) (cokernel.condition P.2.1.f)
  have hS : IsColimit S := cokernelIsCokernel P.2.1.f
  have hK : IsLimit (KernelFork.ofι P.2.1.f (cokernel.condition P.2.1.f)) :=
    Abelian.monoIsKernelOfCokernel S hS
  exact isKernelCompMono hK P.2.2.f (h := P.d₁) rfl

#print axioms nativeD5OriginalOldSameUEnd_firstColumnCofork_isColimit
#print axioms nativeD5OriginalOldSameUEnd_firstColumnFork_isLimit
#print axioms nativeD5OriginalOldSameUEnd_firstCokernelOnDOne_isLimit
end HigherReconstruction.D5ActualAffine
end
