import D5ActualPublishedClosedFibreSameOldUSectionTensor
import D5ActualOriginalKarMarkedChoice

/-! Evaluate the original two marked arrows, not a new summand, on the
actual old window of each published nonreduced fibre face. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)
variable (I : Finset (Option (Fin 5)))

def nativeD5OriginalKappaOldUMarkedSectionsUnit :
    NativeD5OriginalKappaOldWindowRing K I →ₗ[NativeD5OriginalKappaOldWindowRing K I]
      NativeD5OriginalKappaOldWindowUSections K U I :=
  (D.unit.val.app (op (actualOldKappaFiniteWindow K I))).hom

def nativeD5OriginalKappaOldUMarkedSectionsProjection :
    NativeD5OriginalKappaOldWindowUSections K U I →ₗ[NativeD5OriginalKappaOldWindowRing K I]
      NativeD5OriginalKappaOldWindowRing K I :=
  (D.projection.val.app (op (actualOldKappaFiniteWindow K I))).hom

theorem nativeD5OriginalKappaOldUMarkedSections_split :
    (nativeD5OriginalKappaOldUMarkedSectionsProjection D I).comp
      (nativeD5OriginalKappaOldUMarkedSectionsUnit D I) = LinearMap.id := by
  apply LinearMap.ext
  intro r
  exact congrArg (fun a : End (nativeStructureModule (independentOldRawScheme K)) =>
    evalLinear (actualOldKappaFiniteWindow K I) (nativeStructureModule (independentOldRawScheme K))
      a r) D.isSplit

theorem nativeD5OriginalKappaOldUMarkedSections_reads_mark :
    letI := nativeActualOldCartanEndAlgebra U
    evalLinear (actualOldKappaFiniteWindow K I) U (D.actualOrdinaryDiagram.E none) =
      (nativeD5OriginalKappaOldUMarkedSectionsUnit D I).comp
        (nativeD5OriginalKappaOldUMarkedSectionsProjection D I) := by
  letI := nativeActualOldCartanEndAlgebra U
  exact congrArg (evalLinear (actualOldKappaFiniteWindow K I) U)
    D.actualOrdinaryDiagram_reads_free

#print axioms nativeD5OriginalKappaOldUMarkedSections_split
#print axioms nativeD5OriginalKappaOldUMarkedSections_reads_mark
end HigherReconstruction.D5ActualAffine
end
