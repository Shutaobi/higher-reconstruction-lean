import D5ActualOriginalOldBXFieldSectionScalar
import D5ActualOriginalKarMarkedChoice

/-! Before extending the scalars, evaluate the two genuine marked
morphisms of the supplied original U on the original affine BX window.
Their splitting is obtained from the actual sheaf splitting. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

def nativeD5OriginalOldBXSectionsUnit :
    chartRing (nativeD5OriginalOldBXWindow K) →ₗ[chartRing (nativeD5OriginalOldBXWindow K)]
      chartSections (nativeD5OriginalOldBXWindow K) U :=
  (D.unit.val.app (op (nativeD5OriginalOldBXWindow K))).hom

def nativeD5OriginalOldBXSectionsProjection :
    chartSections (nativeD5OriginalOldBXWindow K) U →ₗ[chartRing (nativeD5OriginalOldBXWindow K)]
      chartRing (nativeD5OriginalOldBXWindow K) :=
  (D.projection.val.app (op (nativeD5OriginalOldBXWindow K))).hom

theorem nativeD5OriginalOldBXSections_split :
    (nativeD5OriginalOldBXSectionsProjection D).comp (nativeD5OriginalOldBXSectionsUnit D) =
      LinearMap.id := by
  apply LinearMap.ext
  intro r
  exact congrArg (fun a : End (nativeStructureModule (independentOldRawScheme K)) =>
    evalLinear (nativeD5OriginalOldBXWindow K) (nativeStructureModule (independentOldRawScheme K))
      a r) D.isSplit

theorem nativeD5OriginalOldBXSections_reads_mark :
    letI := nativeActualOldCartanEndAlgebra U
    evalLinear (nativeD5OriginalOldBXWindow K) U (D.actualOrdinaryDiagram.E none) =
      (nativeD5OriginalOldBXSectionsUnit D).comp (nativeD5OriginalOldBXSectionsProjection D) := by
  letI := nativeActualOldCartanEndAlgebra U
  exact congrArg (evalLinear (nativeD5OriginalOldBXWindow K) U) D.actualOrdinaryDiagram_reads_free

#print axioms nativeD5OriginalOldBXSections_split
#print axioms nativeD5OriginalOldBXSections_reads_mark
end HigherReconstruction.D5ActualAffine
end
