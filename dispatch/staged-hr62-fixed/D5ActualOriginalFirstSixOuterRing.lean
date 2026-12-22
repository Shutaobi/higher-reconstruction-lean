import D5ActualOriginalSixSpecChartScalars
import D5ActualOriginalFirstOrderedAtlas
import D5ActualOuterRingSquareOfExactSpecMaps

/-! Cartan to disk on each actually inherited first-arc open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalCartanBase
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5FirstArcSixOuterRingSquare (a : Fin 6) :
    letI := originalWireArcDiskAlgebra c
    NativeActualOuterRingSquare (originalSixArcToOld K c) (nativeD5OriginalSixOrderedAtlas K a)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
      (nativeActualContractionGammaHom (nativeD5SixArcToActualDisk K c i hi)) := by
  letI := originalWireArcDiskAlgebra c
  let b := nativeD5SixChartIndex a
  let q := originalSixSurfaceWhole K b
  letI := nativeD5OriginalSixChartOpen K b
  letI := originalSixArcIncl_open K c b
  exact NativeActualOuterRingSquare.ofExactSpecMaps
    (originalSixArcToOld K c) (nativeD5SixToActualCartan K) (nativeD5SixArcToActualDisk K c i hi)
    (originalSixChartOpen K b) (originalSixArcIncl K c b)
    (CommRingCat.ofHom (q.comp (originalBToSurface K)))
    (CommRingCat.ofHom (diskToFirstArcTensor c q))
    (CommRingCat.ofHom (chartToFirstArcTensor c q))
    (originalChart_arc_ring_pushout c q)
    (nativeD5SixToActualCartan_chart K b)
    (nativeD5SixArcToActualDisk_chart K c i hi b)
    (originalSixArcToOld_reads K c b)
    (nativeD5ArcSixOrderedAtlas_inverse K c a).symm

#print axioms nativeD5FirstArcSixOuterRingSquare
end HigherReconstruction.D5ActualAffine
end
