import HROriginalKMSixArcTripleTensor
import HROriginalKMSixCompletedProductTriples

/-! Exact second-stage triple tensor/actual product comparison.
The source of the second change is the previously identified true
arc triple, and the base is its actual affine contraction target. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedTripleTensor

open CategoryTheory
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
open HROriginalKMSixProductTriples HROriginalKMSixOldTripleCocycle HROriginalKMSixCompletedProductTriples
open HROriginalKMSixArcTripleTensor HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcTensorPushouts
open HROriginalKMPrincipalPushoutLocalization
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5)) (t i : K) (hi : i ^ 2 = -1)

local notation "QA" => originalSixSurfaceWhole K a
local notation "QT" => originalSixTripleSurface K a b d
local notation "E" => firstArcTensor t QA
local notation "F" => firstArcTensor t QT
local notation "T" => secondCompletedArcTensor t QA i hi
local notation "U" => secondCompletedArcTensor t QT i hi

omit [CharZero K] in
private theorem originalTriple_over_wire : (originalSixTripleMainRing K a b d).comp QA = QT := rfl

def originalSixCompletedTripleTensorMap : T →+* U :=
  originalChart_secondArcMap t QA QT (originalSixTripleMainRing K a b d) (originalTriple_over_wire K a b d) i hi

private theorem completedTriple_productDen :
    firstArcToSecondArcTensor t QA i hi (originalSixArcPairFstDen K t a b * originalSixArcPairFstDen K t a d) =
      originalSixCompletedPairFstDen K t a b i hi * originalSixCompletedPairFstDen K t a d i hi :=
  map_mul (firstArcToSecondArcTensor t QA i hi) (originalSixArcPairFstDen K t a b) (originalSixArcPairFstDen K t a d)

private def completedTripleData :
    Data (Surface t) (Local.BaseRing t) E F T U
      (originalSixArcTripleProductRing K a b d t) (originalSixCompletedTripleProductRing K a b d t i hi) where
  d := originalSixArcPairFstDen K t a b * originalSixArcPairFstDen K t a d
  r := morphism t
  rE := affineTargetToFirstArc t QA i hi
  rF := affineTargetToFirstArc t QT i hi
  b := originalSixArcTripleTensorMap K a b d t
  tS := completedTargetToSecondArcTensor t QA i hi
  tE := firstArcToSecondArcTensor t QA i hi
  uS := completedTargetToSecondArcTensor t QT i hi
  uF := firstArcToSecondArcTensor t QT i hi
  m := originalSixCompletedTripleTensorMap K a b d t i hi
  tPush := originalChart_completion_ring_pushout t QA i hi
  uPush := originalChart_completion_ring_pushout t QT i hi
  bOver := originalChart_firstArcMap_over_actual_target t QA QT (originalSixTripleMainRing K a b d)
    (originalTriple_over_wire K a b d) i hi
  mS := RingHom.ext (originalChart_secondArcMap_reads_completed_target t QA QT (originalSixTripleMainRing K a b d)
    (originalTriple_over_wire K a b d) i hi)
  mE := RingHom.ext (originalChart_secondArcMap_reads_first_chart t QA QT (originalSixTripleMainRing K a b d)
    (originalTriple_over_wire K a b d) i hi)
  e := originalSixArcTripleProductEquiv K a b d t
  read := RingHom.ext (originalSixArcTripleProductEquiv_reads K a b d t)
  oldLoc := (inferInstance : IsLocalization.Away (originalSixArcPairFstDen K t a b * originalSixArcPairFstDen K t a d)
    (originalSixArcTripleProductRing K a b d t))
  newLoc := by
    rw [completedTriple_productDen K a b d t i hi]
    exact (inferInstance : IsLocalization.Away
      (originalSixCompletedPairFstDen K t a b i hi * originalSixCompletedPairFstDen K t a d i hi)
      (originalSixCompletedTripleProductRing K a b d t i hi))

def originalSixCompletedTripleProductEquiv :
    originalSixCompletedTripleProductRing K a b d t i hi ≃+* U :=
  (completedTripleData K a b d t i hi).principalEquiv

theorem originalSixCompletedTripleProductEquiv_reads (z : T) :
    originalSixCompletedTripleProductEquiv K a b d t i hi
        (algebraMap T (originalSixCompletedTripleProductRing K a b d t i hi) z) =
      originalSixCompletedTripleTensorMap K a b d t i hi z :=
  (completedTripleData K a b d t i hi).principalEquiv_reads z

#print axioms originalSixCompletedTripleProductEquiv
#print axioms originalSixCompletedTripleProductEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedTripleTensor
