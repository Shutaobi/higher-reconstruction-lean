import D5ActualPublishedClosedFibreWindowMatrixComposition
import D5ActualPublishedClosedFibreSameUSectionProjectorMatrix
import D5ActualModuleIdempotentFixedSummand

/-! A genuine local sheaf object for the same U on an original κ
face, using the actual scalar matrix of the rho-base-changed finite
free split. Its fixed summand is the kernel of 1 minus that exact
matrix morphism of the native free meet structure sheaf. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)

def nativeD5OriginalKappaSameULocalProjector :
    let I := s.image nativeD5SixChartIndex
    let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
    End (nativeD5OriginalKappaWindowFreeSheaf K c i hi I F.n) :=
  let I := s.image nativeD5SixChartIndex
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  nativeD5OriginalKappaWindowMatrixEnd K c i hi I F.n F.scalarMatrix

theorem nativeD5OriginalKappaSameULocalProjector_idempotent :
    let E := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
    E ≫ E = E := by
  let I := s.image nativeD5SixChartIndex
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  exact nativeD5OriginalKappaWindowMatrixEnd_idempotent K c i hi I F.n
    F.scalarMatrix F.scalarMatrix_idempotent

def nativeD5OriginalKappaSameULocalModule :
    (publishedCompletedFieldFibre K c i hi (residue c)).Modules :=
  nativeActualModuleFixedSummand (nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs)

#print axioms nativeD5OriginalKappaSameULocalProjector
#print axioms nativeD5OriginalKappaSameULocalProjector_idempotent
#print axioms nativeD5OriginalKappaSameULocalModule
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
