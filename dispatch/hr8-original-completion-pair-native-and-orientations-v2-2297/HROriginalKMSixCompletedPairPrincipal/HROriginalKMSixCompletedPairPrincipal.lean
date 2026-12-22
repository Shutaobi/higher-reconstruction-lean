import HROriginalKMSixArcPairPrincipal
import HROriginalKMTensorInducedReads

/-! The second principal-open comparison is now over the particular
affine contraction target of the actual arc, not over the Cartan
parameter ring.  Both of its distinguished input ring maps agree
with the actual completed-tensor functor. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairPrincipal

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMTensorUniversalTools HROriginalKMTensorPrincipalTransport HROriginalKMTensorInducedReads
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (a b : Option (Fin 5)) (i : K) (hi : i ^ 2 = -1)

local notation "QA" => originalSixSurfaceWhole K a
local notation "QB" => originalSixSurfacePair K a b
local notation "EA" => firstArcTensor c QA
local notation "EB" => firstArcTensor c QB

def originalSixCompletedPairFstMap :
    secondCompletedArcTensor c QA i hi →+* secondCompletedArcTensor c QB i hi :=
  originalChart_secondArcMap c QA QB (originalSixPairFstRing K a b).hom rfl i hi

def originalSixCompletedPairFstDen : secondCompletedArcTensor c QA i hi :=
  firstArcToSecondArcTensor c QA i hi (originalSixArcPairFstDen K c a b)

private theorem firstArcPair_over_affineTarget :
    (originalSixArcPairFstMap K c a b).comp (affineTargetToFirstArc c QA i hi) =
      affineTargetToFirstArc c QB i hi :=
  originalChart_firstArcMap_over_actual_target c QA QB (originalSixPairFstRing K a b).hom rfl i hi

private theorem firstArcPair_literal_read :
    (originalSixArcPairFstPrincipalEquiv K c a b).toRingHom.comp
        (algebraMap EA (Localization.Away (originalSixArcPairFstDen K c a b))) =
      originalSixArcPairFstMap K c a b :=
  RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K c a b)

def originalSixCompletedPairFstPrincipalEquiv :
    Localization.Away (originalSixCompletedPairFstDen K c a b i hi) ≃+*
      secondCompletedArcTensor c QB i hi := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) EA := chartAffineContractionAlgebra c QA i hi
  letI : Algebra (Surface c) EB := chartAffineContractionAlgebra c QB i hi
  exact actualTensorPrincipalTransport (Surface c) (Local.BaseRing c) EA EB (originalSixArcPairFstDen K c a b)
    (originalSixArcPairFstMap K c a b) (firstArcPair_over_affineTarget K c a b i hi)
    (originalSixArcPairFstPrincipalEquiv K c a b) (firstArcPair_literal_read K c a b)

private def inducedCompletionProjection :
    secondCompletedArcTensor c QA i hi →+* secondCompletedArcTensor c QB i hi := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) EA := chartAffineContractionAlgebra c QA i hi
  letI : Algebra (Surface c) EB := chartAffineContractionAlgebra c QB i hi
  exact tensorInduced_map (Surface c) (Local.BaseRing c) EA EB (originalSixArcPairFstMap K c a b)
    (firstArcPair_over_affineTarget K c a b i hi)

private theorem sameCompletedProjection :
    inducedCompletionProjection K c a b i hi = originalSixCompletedPairFstMap K c a b i hi := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) EA := chartAffineContractionAlgebra c QA i hi
  letI : Algebra (Surface c) EB := chartAffineContractionAlgebra c QB i hi
  apply tensorRingHom_ext (Surface c) (Local.BaseRing c) EA
  · apply RingHom.ext
    intro x
    exact (tensorInduced_map_reads_left (Surface c) (Local.BaseRing c) EA EB (originalSixArcPairFstMap K c a b)
      (firstArcPair_over_affineTarget K c a b i hi) x).trans
      (originalChart_secondArcMap_reads_completed_target c QA QB (originalSixPairFstRing K a b).hom rfl i hi x).symm
  · apply RingHom.ext
    intro x
    exact (tensorInduced_map_reads_right (Surface c) (Local.BaseRing c) EA EB (originalSixArcPairFstMap K c a b)
      (firstArcPair_over_affineTarget K c a b i hi) x).trans
      (originalChart_secondArcMap_reads_first_chart c QA QB (originalSixPairFstRing K a b).hom rfl i hi x).symm

theorem originalSixCompletedPairFstPrincipalEquiv_reads (z : secondCompletedArcTensor c QA i hi) :
    originalSixCompletedPairFstPrincipalEquiv K c a b i hi
        (algebraMap (secondCompletedArcTensor c QA i hi)
          (Localization.Away (originalSixCompletedPairFstDen K c a b i hi)) z) =
      originalSixCompletedPairFstMap K c a b i hi z := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) EA := chartAffineContractionAlgebra c QA i hi
  letI : Algebra (Surface c) EB := chartAffineContractionAlgebra c QB i hi
  exact (actualTensorPrincipalTransport_reads (Surface c) (Local.BaseRing c) EA EB (originalSixArcPairFstDen K c a b)
    (originalSixArcPairFstMap K c a b) (firstArcPair_over_affineTarget K c a b i hi)
    (originalSixArcPairFstPrincipalEquiv K c a b) (firstArcPair_literal_read K c a b) z).trans
    (DFunLike.congr_fun (sameCompletedProjection K c a b i hi) z)

#print axioms originalSixCompletedPairFstPrincipalEquiv
#print axioms originalSixCompletedPairFstPrincipalEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairPrincipal
