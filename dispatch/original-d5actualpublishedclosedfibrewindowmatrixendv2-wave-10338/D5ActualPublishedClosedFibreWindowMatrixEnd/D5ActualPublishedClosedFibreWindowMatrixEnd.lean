import D5ActualPublishedClosedFibreSameOldUSectionTensor
import D5ActualMeetEndOpenModule
import D5ActualStructureModuleFiniteProjective
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! An actual matrix of coefficients on one of the literal closed
fibre windows acts on equally many copies of its genuine meet
structure sheaf. Every row is read using the native O(W) scalar
endomorphism, so no independent scalar or sheaf model is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (I : Finset (Option (Fin 5))) (n : ℕ)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ (nativeStructureModule Xκ)

abbrev nativeD5OriginalKappaWindowFreeFamily (_ : Fin n) :
    (publishedCompletedFieldFibre K c i hi (residue c)).Modules := Cκ

abbrev nativeD5OriginalKappaWindowFreeSheaf :
    (publishedCompletedFieldFibre K c i hi (residue c)).Modules :=
  ∏ᶜ nativeD5OriginalKappaWindowFreeFamily K c i hi I n

local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "σκ" => nativeActualMeetEndOpenScalarRingHom Wκ (nativeStructureModule Xκ)

def nativeD5OriginalKappaWindowMatrixRow (E : Fin n → Fin n → Bκ) (j : Fin n) : Pκ ⟶ Cκ :=
  ∑ k : Fin n, Limits.Pi.π Fκ k ≫ σκ (E j k)

def nativeD5OriginalKappaWindowMatrixEnd (E : Fin n → Fin n → Bκ) : End Pκ :=
  Limits.Pi.lift (nativeD5OriginalKappaWindowMatrixRow K c i hi I n E)

theorem nativeD5OriginalKappaWindowMatrixEnd_reads (E : Fin n → Fin n → Bκ) (j : Fin n) :
    nativeD5OriginalKappaWindowMatrixEnd K c i hi I n E ≫ Limits.Pi.π Fκ j =
      ∑ k : Fin n, Limits.Pi.π Fκ k ≫ σκ (E j k) :=
  Limits.Pi.lift_π (nativeD5OriginalKappaWindowMatrixRow K c i hi I n E) j

#print axioms nativeD5OriginalKappaWindowFreeSheaf
#print axioms nativeD5OriginalKappaWindowMatrixEnd
#print axioms nativeD5OriginalKappaWindowMatrixEnd_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
