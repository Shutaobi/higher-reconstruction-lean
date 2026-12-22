import D5ActualOriginalEndCechOrderedBoundaryToCyclesOne
import D5ActualOriginalEndCechOrderedRawQuotientOne
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! The actual ordered degree-one cycle quotient as the ordinary
categorical cokernel of boundaries into the actual kernel. The cone,
cocone, and class projection are all the original maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

attribute [local instance] ModuleCat.hasCokernels_moduleCat

local notation "O" => NativeD5OriginalEndCechOrderedSlots K T
local notation "d" => nativeD5OriginalEndCechOrderedDifferentialLinear K T
local notation "Z" => LinearMap.ker (d 1)
local notation "B" => nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T

def nativeD5OriginalEndCechOrderedOutOneArrow :
    ModuleCat.of ℤ (O 1) ⟶ ModuleCat.of ℤ (O 2) :=
  ModuleCat.ofHom (d 1)

def nativeD5OriginalEndCechOrderedKernelOneLimit :
    IsLimit (ModuleCat.kernelCone (nativeD5OriginalEndCechOrderedOutOneArrow K T)) :=
  ModuleCat.kernelIsLimit _

def nativeD5OriginalEndCechOrderedIntoCyclesOneArrow :
    ModuleCat.of ℤ (O 0) ⟶ ModuleCat.of ℤ Z :=
  ModuleCat.ofHom (nativeD5OriginalEndCechOrderedBoundaryToCyclesOne K T)

private theorem intoCyclesOne_range :
    LinearMap.range (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T).hom = B :=
  nativeD5OriginalEndCechOrderedBoundaryToCyclesOne_range K T

private theorem oneRangeQuotient_eq :
    ModuleCat.of ℤ (Z ⧸ LinearMap.range (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T).hom) =
      ModuleCat.of ℤ (NativeD5EndCechOrderedRawCohOne K T) :=
  congrArg (fun P : Submodule ℤ Z => ModuleCat.of ℤ (Z ⧸ P)) (intoCyclesOne_range K T)

def nativeD5OriginalEndCechOrderedCokernelOneIso :
    cokernel (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T) ≅
      ModuleCat.of ℤ (NativeD5EndCechOrderedRawCohOne K T) :=
  ModuleCat.cokernelIsoRangeQuotient _ ≪≫ eqToIso (oneRangeQuotient_eq K T)

private theorem quotientModuleEquality_read_mkQ
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {P Q : Submodule R M} (h : P = Q) :
    ModuleCat.ofHom P.mkQ ≫
        (eqToIso (congrArg (fun J : Submodule R M => ModuleCat.of R (M ⧸ J)) h)).hom =
      ModuleCat.ofHom Q.mkQ := by
  subst Q
  simp

theorem nativeD5OriginalEndCechOrderedCokernelOneIso_π :
    cokernel.π (nativeD5OriginalEndCechOrderedIntoCyclesOneArrow K T) ≫
        (nativeD5OriginalEndCechOrderedCokernelOneIso K T).hom =
      ModuleCat.ofHom (nativeD5OriginalEndCechOrderedBoundarySubmoduleOne K T).mkQ := by
  rw [nativeD5OriginalEndCechOrderedCokernelOneIso, Iso.trans_hom, ← Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  exact quotientModuleEquality_read_mkQ (R := ℤ) (intoCyclesOne_range K T)

#print axioms nativeD5OriginalEndCechOrderedOutOneArrow
#print axioms nativeD5OriginalEndCechOrderedKernelOneLimit
#print axioms nativeD5OriginalEndCechOrderedIntoCyclesOneArrow
#print axioms nativeD5OriginalEndCechOrderedCokernelOneIso
#print axioms nativeD5OriginalEndCechOrderedCokernelOneIso_π
end HigherReconstruction.D5ActualAffine
end
