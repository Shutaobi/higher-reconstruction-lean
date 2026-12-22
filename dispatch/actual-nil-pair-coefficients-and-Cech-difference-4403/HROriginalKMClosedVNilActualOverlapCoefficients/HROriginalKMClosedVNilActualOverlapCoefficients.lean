import HROriginalKMClosedVNilActualAdjacentMarks
import HROriginalKMClosedVNilActualLaurentReads
import HROriginalKMClosedVNilOverlapFractions

/-! The actual two nonzero nil-overlap section ideals each have
a full Laurent coefficient from the original principal ring.
There is no completeness assumption on a coefficient array. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalKMOriginalFieldFibrePairs
open HROriginalKMClosedVSpecialization HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilFractionFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
local instance closedVNilFractionPairRing (j : Fin 4) : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some j.castSucc) (some j.succ))
    i hi (residue c)

theorem closedVNilActualFirstOverlapCoefficient (z : OriginalClosedAdjacentPairRing K c i hi 1) :
    ∃ L : ClosedVReferenceTorus K, closedVAdjNilFst K c i hi 1 * z =
      closedVAdjNilFst K c i hi 1 * closedVNilLaurentFirst K c i hi L := by
  let f := closedVAdjFst K c i hi 1
  let d := closedVAdjDen K c i hi 1
  have h : f d * closedVNilLaurentFirst K c i hi (closedVReferenceCoord K) = 1 := by
    rw [show d = closedVActualPolynomialRead K c i hi 1 (closedVq K) from closedVAdjDen_read K c i hi 1]
    exact closedVNilLaurentFirst_invDen K c i hi
  exact closedVNilOverlapCoefficient K false (closedVActualPolynomialRead K c i hi 1)
    (closedVActualPolynomialRead_surjective K c i hi 1) f d
    (originalSixFieldPairFstEquiv K c i hi (residue c) (some 1) (some 2))
    (originalSixFieldPairFstEquiv_read K c i hi (residue c) (some 1) (some 2))
    (closedVAdjNilFst K c i hi 1) (closedVAdjNilFst_one_kills_p K c i hi)
    (closedVNilLaurentFirst K c i hi) (closedVReferenceNegative K)
    (closedVNilLaurentFirst_fst K c i hi) (closedVReferenceCoord K) h z

theorem closedVNilActualSecondOverlapCoefficient (z : OriginalClosedAdjacentPairRing K c i hi 2) :
    ∃ L : ClosedVReferenceTorus K, closedVAdjNilFst K c i hi 2 * z =
      closedVAdjNilFst K c i hi 2 * closedVNilLaurentSecond K c i hi L := by
  let f := closedVAdjFst K c i hi 2
  let d := closedVAdjDen K c i hi 2
  have h : f d * closedVNilLaurentSecond K c i hi (closedVReferenceInv K) = 1 := by
    rw [show d = closedVActualPolynomialRead K c i hi 2 (closedVq K) from closedVAdjDen_read K c i hi 2]
    exact closedVNilLaurentSecond_invDen K c i hi
  exact closedVNilOverlapCoefficient K false (closedVActualPolynomialRead K c i hi 2)
    (closedVActualPolynomialRead_surjective K c i hi 2) f d
    (originalSixFieldPairFstEquiv K c i hi (residue c) (some 2) (some 3))
    (originalSixFieldPairFstEquiv_read K c i hi (residue c) (some 2) (some 3))
    (closedVAdjNilFst K c i hi 2) (closedVAdjNilFst_two_kills_p K c i hi)
    (closedVNilLaurentSecond K c i hi) (closedVReferenceRead K)
    (closedVNilLaurentSecond_fst K c i hi) (closedVReferenceInv K) h z

#print axioms closedVNilActualFirstOverlapCoefficient
#print axioms closedVNilActualSecondOverlapCoefficient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
