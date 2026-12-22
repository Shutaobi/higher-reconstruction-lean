import HROriginalKMTensorClosedSurj
import HROriginalKMOriginalArcChartFunctor

/-! The literal first arc map and actual second adic map of a
surjective old ring map remain surjective on the same chart. No
flatness, smoothness or closed-graph re-selection is required. -/
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcChartClosedSurj
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartCompletedRings
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HROriginalKMTensorClosedSurj
universe u
variable {K E F : Type u} [Field K] [CommRing E] [CommRing F]
variable (c : K)
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* F)
variable (a : E →+* F) (ha : a.comp q = q')

theorem originalChart_firstArcMap_surjective (h : Function.Surjective a) :
    Function.Surjective (originalChart_firstArcMap c q q' a ha) := by
  letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra (OriginalParameters K) E := originalWireArcChartAlgebra q
  letI : Algebra (OriginalParameters K) F := originalWireArcChartAlgebra q'
  exact tensor_chart_surj_of_generator_reads (OriginalParameters K) (Base K) E F
    (originalChart_firstArcMap c q q' a ha) a h
    (originalChart_firstArcMap_reads_base c q q' a ha)
    (originalChart_firstArcMap_reads_chart c q q' a ha)

variable [CharZero K] (i : K) (hi : i ^ 2 = -1)

theorem originalChart_secondArcMap_surjective (h : Function.Surjective a) :
    Function.Surjective (originalChart_secondArcMap c q q' a ha i hi) := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (firstArcTensor c q') := chartAffineContractionAlgebra c q' i hi
  exact tensor_chart_surj_of_generator_reads (Surface c) (Local.BaseRing c)
    (firstArcTensor c q) (firstArcTensor c q')
    (originalChart_secondArcMap c q q' a ha i hi)
    (originalChart_firstArcMap c q q' a ha)
    (originalChart_firstArcMap_surjective c q q' a ha h)
    (originalChart_secondArcMap_reads_completed_target c q q' a ha i hi)
    (originalChart_secondArcMap_reads_first_chart c q q' a ha i hi)

#print axioms originalChart_firstArcMap_surjective
#print axioms originalChart_secondArcMap_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcChartClosedSurj
