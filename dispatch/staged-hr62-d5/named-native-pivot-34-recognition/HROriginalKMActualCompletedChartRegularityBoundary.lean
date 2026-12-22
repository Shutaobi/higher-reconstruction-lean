import HROriginalKMNamedRegularityInputs
import HROriginalKMExactDiskLocal
import HROriginalKMExactDiskAdicComplete
import HROriginalKMSameOriginAdicCompletion

/-! Feed the genuine original disk, affine surface, and chart tensor
to the named regularity boundaries. No external input is declared
as an axiom. In particular regularity of the actual arc chart is a
separate hypothesis, not attributed to normality of the target. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire

open GenericDoubleRoot Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalWireArcRingPushout HROriginalKMOriginalWireArcScalarSquare
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def originalExactAffineDiskScalar : Base K →+* Surface c :=
  (Ideal.Quotient.mk (equation c)).comp MvPolynomial.C

omit [CharZero K] in
theorem originalExactAffineDiskScalar_finiteType : (originalExactAffineDiskScalar c).FiniteType := by
  letI : Algebra (Base K) (Surface c) := (originalExactAffineDiskScalar c).toAlgebra
  let f : MvPolynomial Coord (Base K) →ₐ[Base K] Surface c :=
    { toRingHom := Ideal.Quotient.mk (equation c)
      commutes' := fun _ => rfl }
  exact Algebra.FiniteType.of_surjective f Ideal.Quotient.mk_surjective

omit [CharZero K] in
theorem originalExactAffineTarget_G_Ring (tag07PX : G_Ring_07PX.{u}) : G_Ring (Surface c) := by
  letI : IsLocalRing (Base K) := actualArcDisk_isLocalRing (K := K)
  have hc : IsAdicComplete (IsLocalRing.maximalIdeal (Base K)) (Base K) := by
    rw [actualArcDisk_maximalIdeal]
    exact actualArcDisk_isAdicComplete
  exact tag07PX (Base K) (Surface c) (originalExactAffineDiskScalar c)
    disk_noetherian hc (originalExactAffineDiskScalar_finiteType c)

theorem actualOriginalCompletionMap_regular (tag07PX : G_Ring_07PX.{u})
    (tag0AH2 : RegularCompletion_0AH2.{u}) : RegularRingMap (morphism c) :=
  tag0AH2 (Surface c) (Local.BaseRing c) (closed c) (morphism c) (completion c).toRingEquiv
    (RingHom.ext fun x => completion_apply c x) (originalExactAffineTarget_G_Ring c tag07PX)

variable {Q : Type u} [CommRing Q]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* Q)
variable (i : K) (hi : i ^ 2 = -1)

theorem actualArcToCompletedMap_regular (tag07C1 : RegularBaseChange_07C1.{u})
    (h : RegularRingMap (morphism c)) (hft : (affineTargetToFirstArc c q i hi).FiniteType) :
    RegularRingMap (firstArcToSecondArcTensor c q i hi) :=
  tag07C1 (Surface c) (Local.BaseRing c) (firstArcTensor c q)
    (morphism c) (affineTargetToFirstArc c q i hi) h hft

theorem actualCompletedChart_regular_of_namedInputs
    (tag07PX : G_Ring_07PX.{u}) (tag0AH2 : RegularCompletion_0AH2.{u})
    (tag07C1 : RegularBaseChange_07C1.{u}) (tag0H7S : RegularAscends_0H7S.{u})
    (hft : (affineTargetToFirstArc c q i hi).FiniteType)
    (h_arc : RegularRing (firstArcTensor c q))
    (h_complete_noeth : IsNoetherianRing (secondCompletedArcTensor c q i hi)) :
    RegularRing (secondCompletedArcTensor c q i hi) :=
  tag0H7S (firstArcTensor c q) (secondCompletedArcTensor c q i hi)
    (firstArcToSecondArcTensor c q i hi)
    (actualArcToCompletedMap_regular c q i hi tag07C1
      (actualOriginalCompletionMap_regular c tag07PX tag0AH2) hft)
    h_complete_noeth h_arc

#print axioms originalExactAffineDiskScalar_finiteType
#print axioms originalExactAffineTarget_G_Ring
#print axioms actualOriginalCompletionMap_regular
#print axioms actualArcToCompletedMap_regular
#print axioms actualCompletedChart_regular_of_namedInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
