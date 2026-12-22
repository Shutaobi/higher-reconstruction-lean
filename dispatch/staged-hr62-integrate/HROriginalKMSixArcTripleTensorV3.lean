import HROriginalKMSixOldTripleCocycle
import HROriginalKMPrincipalPushoutLocalizationInverse

/-! The first arc triple chart is the tensor of the *same old triple
ring*. Its product-principal representation is derived using the two
already specified actual ring pushouts, including exact reads. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcTripleTensor

open CategoryTheory
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings HROriginalKMSixArcPairPrincipal
open HROriginalKMSixProductTriples HROriginalKMSixOldTripleCocycle HROriginalKMOriginalCartanBase
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcTensorPushouts
open HROriginalKMPrincipalPushoutLocalization
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5)) (t : K)

local notation "QA" => originalSixSurfaceWhole K a
local notation "QT" => originalSixTripleSurface K a b d
local notation "E" => originalSixChartRing K a
local notation "F" => originalSixTripleProductRing K a b d
local notation "T" => firstArcTensor t QA
local notation "U" => firstArcTensor t QT

omit [CharZero K] in
private theorem originalTriple_over_wire : (originalSixTripleMainRing K a b d).comp QA = QT := rfl

def originalSixArcTripleTensorMap : T →+* U :=
  originalChart_firstArcMap t QA QT (originalSixTripleMainRing K a b d) (originalTriple_over_wire K a b d)

omit [CharZero K] in
private theorem arcTriple_productDen :
    chartToFirstArcTensor t QA (originalSixPairFstDen K a b * originalSixPairFstDen K a d) =
      originalSixArcPairFstDen K t a b * originalSixArcPairFstDen K t a d :=
  map_mul (chartToFirstArcTensor t QA) (originalSixPairFstDen K a b) (originalSixPairFstDen K a d)

private def arcTripleData : Data (OriginalParameters K) (Base K) E F T U F (originalSixArcTripleProductRing K a b d t) where
  d := originalSixPairFstDen K a b * originalSixPairFstDen K a d
  r := parameter t
  rE := RingHom.comp QA (originalBToSurface K)
  rF := RingHom.comp QT (originalBToSurface K)
  b := originalSixTripleMainRing K a b d
  tS := diskToFirstArcTensor t QA
  tE := chartToFirstArcTensor t QA
  uS := diskToFirstArcTensor t QT
  uF := chartToFirstArcTensor t QT
  m := originalSixArcTripleTensorMap K a b d t
  tPush := originalChart_arc_ring_pushout t QA
  uPush := originalChart_arc_ring_pushout t QT
  bOver := by
    rw [← RingHom.comp_assoc, originalTriple_over_wire]
  mS := RingHom.ext (originalChart_firstArcMap_reads_base t QA QT (originalSixTripleMainRing K a b d)
    (originalTriple_over_wire K a b d))
  mE := RingHom.ext (originalChart_firstArcMap_reads_chart t QA QT (originalSixTripleMainRing K a b d)
    (originalTriple_over_wire K a b d))
  e := RingEquiv.refl F
  read := rfl
  oldLoc := (inferInstance : IsLocalization.Away (originalSixPairFstDen K a b * originalSixPairFstDen K a d) F)
  newLoc := by
    rw [arcTriple_productDen K a b d t]
    exact (inferInstance : IsLocalization.Away
      (originalSixArcPairFstDen K t a b * originalSixArcPairFstDen K t a d)
      (originalSixArcTripleProductRing K a b d t))

def originalSixArcTripleProductEquiv :
    originalSixArcTripleProductRing K a b d t ≃+* U :=
  (arcTripleData K a b d t).principalEquiv

omit [CharZero K] in
theorem originalSixArcTripleProductEquiv_reads (z : T) :
    originalSixArcTripleProductEquiv K a b d t (algebraMap T (originalSixArcTripleProductRing K a b d t) z) =
      originalSixArcTripleTensorMap K a b d t z :=
  (arcTripleData K a b d t).principalEquiv_reads z

#print axioms originalSixArcTripleProductEquiv
#print axioms originalSixArcTripleProductEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcTripleTensor
