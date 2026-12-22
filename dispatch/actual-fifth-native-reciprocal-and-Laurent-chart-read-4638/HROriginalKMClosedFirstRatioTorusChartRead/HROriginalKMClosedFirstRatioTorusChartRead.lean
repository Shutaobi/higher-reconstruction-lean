import HROriginalKMClosedFirstRatioComponentMixedAtoms
import HROriginalKMClosedVActualWholeTorus

/-! The actual V-side leg of every mixed closed fibre overlap reads
the same ground scalar and inverse of the marked first ratio. -/
open CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open W4Universal GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalFieldFibrePairs HROriginalKMClosedVSpecialization
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

local instance fifthRatioClosedChartRing : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
local instance fifthRatioClosedPairRing : CommRing (ClosedSixthMixedField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K none (some r)) i hi (residue c)

def closedFirstRatioFromV : ClosedVField K c i hi r →+* ClosedVReferenceTorus K :=
  (closedSixthMixedFieldEquiv K c i hi r).toRingHom.comp (originalSixFieldPairSnd K c i hi (residue c) none (some r))

theorem closedFirstRatioFromV_mark :
    closedFirstRatioFromV K c i hi r (closedVActualTorusMark K c i hi r) = closedVReferenceInv K := by
  change closedSixthMixedFieldEquiv K c i hi r (originalSixFieldPairSnd K c i hi (residue c) none (some r)
    (closedVActualTorusMark K c i hi r)) = _
  rw [closedVActualTorusMark_reads, closedSixthMixedFieldEquiv_snd_ratio]

theorem closedFirstRatioFromV_C (a : K) :
    closedFirstRatioFromV K c i hi r (closedVActualPolynomialRead K c i hi r (MvPolynomial.C a)) =
      closedVReferenceRead K (Polynomial.C a) := by
  let q := originalSixSurfacePair K none (some r)
  let t := originalChartFieldFibre_scalar c q i hi (residue c)
  let T := closedSixthMixedFieldEquiv K c i hi r
  have hS : originalSixFieldPairSnd K c i hi (residue c) none (some r)
      (originalChartFieldFibre_scalar c (originalPivotSurfaceScalar K r) i hi (residue c) a) = t a :=
    originalChartFieldFibreMap_scalar c (originalSixSurfaceWhole K (some r)) q
      (originalSixPairSndRing K none (some r)).hom (originalSixSurfacePair_snd K none (some r)) i hi (residue c) a
  have hF : originalSixFieldPairFst K c i hi (residue c) none (some r)
      (originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi (residue c) a) = t a :=
    originalChartFieldFibreMap_scalar c (originalSixSurfaceWhole K none) q
      (originalSixPairFstRing K none (some r)).hom rfl i hi (residue c) a
  change T (originalSixFieldPairSnd K c i hi (residue c) none (some r)
    (closedVActualPolynomialRead K c i hi r (MvPolynomial.C a))) = _
  rw [closedVActualPolynomialRead_C, hS, ← hF]
  change closedSixthMixedFieldEquiv K c i hi r (originalSixFieldPairFst K c i hi (residue c) none (some r)
      (originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi (residue c) a)) = _
  rw [closedSixthMixedFieldEquiv_fst, closedSixthFieldPolynomialEquiv_scalar]

#print axioms closedFirstRatioFromV_mark
#print axioms closedFirstRatioFromV_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
