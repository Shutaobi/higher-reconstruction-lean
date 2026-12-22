import D5GeoKMOriginalCompletedNativeMixedReciprocal
import D5GeoKMOriginalSixthCompletedNativePushout
import D5GeoKMPrincipalDoubleProjection

/-! Both ordered principal legs into the actual native mixed first
overlap. On the reciprocal U side the sixth chart is first D(Pu),
then D(V); on the V side it is first D(Pv), then D(U). The original
mixed reciprocal gives the only change of presentation between sides. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.HROriginalKMTwoAway
open WireSideBaseChange NamedPrincipalBaseChange
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance nativeMixedProjectionUAction :
    DistribMulAction (ActualUCompletedChart c i) (ActualUCompletedChart c i) :=
  (@Semiring.toModule (ActualUCompletedChart c i)
    (Ideal.Quotient.semiring (relations (actual c i).rev))).toDistribMulAction
local instance nativeMixedProjectionVAction :
    DistribMulAction (KMOverlap.VChart c i) (KMOverlap.VChart c i) :=
  (@Semiring.toModule (KMOverlap.VChart c i)
    (Ideal.Quotient.semiring (relations (actual c i)))).toDistribMulAction

abbrev ActualSixthNativeMixedByRatio :=
  Twice (actualUCompletedPu c i) (coord (actual c i).rev)

abbrev ActualVNativeByPv := Localization.Away (headPv c i)
abbrev ActualVNativeMixedByRatio :=
  Twice (headPv c i) (coord (actual c i))

def actualSixthNativeMixedProjection : ActualSixthCompletedNativeRing c i →+* ActualCompletedUNativeMixed c i :=
  principalToSwappedDouble (actualUCompletedPu c i) (coord (actual c i).rev)

def actualVNativeMixedProjection : ActualVNativeByPv c i →+* ActualCompletedVNativeMixed c i :=
  principalToSwappedDouble (headPv c i) (coord (actual c i))

def actualSixthNativeMixedOrder :
    ActualSixthNativeMixedByRatio c i ≃+* ActualCompletedUNativeMixed c i :=
  swap (actualUCompletedPu c i) (coord (actual c i).rev)

def actualVNativeMixedOrder :
    ActualVNativeMixedByRatio c i ≃+* ActualCompletedVNativeMixed c i :=
  swap (headPv c i) (coord (actual c i))

omit [CharZero K] in
theorem actualSixthNativeMixedProjection_ordered :
    (actualSixthNativeMixedOrder c i).toRingHom.comp
        (algebraMap (ActualSixthCompletedNativeRing c i) (ActualSixthNativeMixedByRatio c i)) =
      actualSixthNativeMixedProjection c i :=
  principalToSwappedDouble_ordered (actualUCompletedPu c i) (coord (actual c i).rev)

omit [CharZero K] in
theorem actualVNativeMixedProjection_ordered :
    (actualVNativeMixedOrder c i).toRingHom.comp
        (algebraMap (ActualVNativeByPv c i) (ActualVNativeMixedByRatio c i)) =
      actualVNativeMixedProjection c i :=
  principalToSwappedDouble_ordered (headPv c i) (coord (actual c i))

omit [CharZero K] in
theorem actualSixthNativeMixedProjection_onChart (a : ActualUCompletedChart c i) :
    actualSixthNativeMixedProjection c i (actualSixthCompletedPuRead c i a) =
      actualCompletedUNativeMixedRead c i (actualCompletedUNativeOverlapRead c i a) :=
  principalToSwappedDouble_read (actualUCompletedPu c i) (coord (actual c i).rev) a

omit [CharZero K] in
theorem actualVNativeMixedProjection_onChart (a : KMOverlap.VChart c i) :
    actualVNativeMixedProjection c i (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) a) =
      actualCompletedVNativeMixedRead c i (actualCompletedVNativeOverlapRead c i a) :=
  principalToSwappedDouble_read (headPv c i) (coord (actual c i)) a

omit [CharZero K] in
theorem actualSixthNativeMixedProjection_isPushout :
    IsPushout (CommRingCat.ofHom (actualSixthCompletedPuRead c i))
      (CommRingCat.ofHom (actualCompletedUNativeOverlapRead c i))
      (CommRingCat.ofHom (actualSixthNativeMixedProjection c i))
      (CommRingCat.ofHom (actualCompletedUNativeMixedRead c i)) :=
  principalToSwappedDouble_isPushout (actualUCompletedPu c i) (coord (actual c i).rev)

omit [CharZero K] in
theorem actualVNativeMixedProjection_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i)))
      (CommRingCat.ofHom (actualCompletedVNativeOverlapRead c i))
      (CommRingCat.ofHom (actualVNativeMixedProjection c i))
      (CommRingCat.ofHom (actualCompletedVNativeMixedRead c i)) :=
  principalToSwappedDouble_isPushout (headPv c i) (coord (actual c i))

theorem actualCompletedMixedProjection_sameBase (a : Local.BaseRing c) :
    actualCompletedNativeMixedReciprocal c i
      (actualVNativeMixedProjection c i
        (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (vChartScalar c i a))) =
      actualSixthNativeMixedProjection c i (originalSixthCompletedBase c i a) := by
  change actualCompletedNativeMixedReciprocal c i
    (actualVNativeMixedProjection c i
      (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (vChartScalar c i a))) =
    actualSixthNativeMixedProjection c i (actualSixthCompletedPuRead c i (sideBase (actual c i).rev a))
  rw [actualVNativeMixedProjection_onChart, actualSixthNativeMixedProjection_onChart]
  exact actualCompletedNativeMixedReciprocal_forward_base c i a

theorem actualCompletedMixedProjection_sixth_ratio :
    (actualCompletedNativeMixedReciprocal c i).symm
      (actualSixthNativeMixedProjection c i (actualSixthCompletedPuRead c i (coord (actual c i).rev))) =
        actualCompletedVNativeMixedRead c i (recipGen (actual c i)) := by
  rw [actualSixthNativeMixedProjection_onChart]
  exact actualCompletedNativeMixedReciprocal_reverse_ratio c i

#print axioms actualSixthNativeMixedProjection_ordered
#print axioms actualVNativeMixedProjection_ordered
#print axioms actualSixthNativeMixedProjection_isPushout
#print axioms actualVNativeMixedProjection_isPushout
#print axioms actualCompletedMixedProjection_sameBase
#print axioms actualCompletedMixedProjection_sixth_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
