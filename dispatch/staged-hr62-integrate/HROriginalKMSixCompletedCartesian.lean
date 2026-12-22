import HROriginalKMSixCompletedContraction
import HROriginalKMSixCompletedInverseAtlas
import HROriginalKMOriginalArcNativeSquares
import HROriginalKMBaseChangeOpenDescent

/-! Complete along the actual affine contraction target of the genuine
arc family, rather than taking completion along the Cartan base. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedCartesian

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple HROriginalKMSixArcContraction HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedToArc
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedInverseAtlas
open HROriginalKMOriginalArcNativeSquares HROriginalKMBaseChangeOpenDescent HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

def originalSixArcActualOpenCover : Scheme.OpenCover.{0} (originalSixArcGlued K t) :=
  Scheme.Cover.mkOfCovers (Option (Fin 5)) (arcSixChart K t) (originalSixArcIncl K t)
    (originalSixArcCover K t) (originalSixArcIncl_open K t)

def originalSixCompletedAdicMap : Spec (CommRingCat.of (Local.BaseRing t)) ⟶ Spec (CommRingCat.of (Surface t)) :=
  exactSpecMap (morphism t)

def originalSixCompletedDescentData :
    Data (originalSixArcActualOpenCover K t) (originalSixArcContraction K t i hi) (originalSixCompletedAdicMap K t)
      (originalSixCompletedToArc K t i hi) (originalSixCompletedContraction K t i hi) where
  square := (originalSixCompletedContraction_original_square K t i hi).symm
  chart := completedSixChart K t i hi
  inc := originalSixCompletedIncl K t i hi
  toOld := originalSixCompletedChartToArc K t i hi
  restricted := originalSixCompletedInverseAtlas_isPullback K t i hi
  localPB a := by
    change IsPullback (originalSixCompletedChartToArc K t i hi a)
      (originalSixCompletedIncl K t i hi a ≫ originalSixCompletedContraction K t i hi)
      (originalSixArcIncl K t a ≫ originalSixArcContraction K t i hi) (originalSixCompletedAdicMap K t)
    rw [originalSixArcContraction_reads, originalSixCompletedContraction_reads]
    exact originalChart_completion_native_pullback t (originalSixSurfaceWhole K a) i hi

theorem originalSixCompleted_global_cartesian :
    IsPullback (originalSixCompletedToArc K t i hi) (originalSixCompletedContraction K t i hi)
      (originalSixArcContraction K t i hi) (originalSixCompletedAdicMap K t) :=
  global_isPullback (originalSixCompletedDescentData K t i hi)

#print axioms originalSixCompletedDescentData
#print axioms originalSixCompleted_global_cartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedCartesian
