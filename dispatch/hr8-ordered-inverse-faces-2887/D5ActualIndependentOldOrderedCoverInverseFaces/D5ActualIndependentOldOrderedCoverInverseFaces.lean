import D5ActualIndependentOldChosenBundleScalars
import D5ActualOriginalSixAffineTensorApplicability
import HROriginalKMIndependentOldRawTwoBaseChanges
import D5ActualBundleTransportRecoverMap

/-! On the independently glued source the transported old cover
still has exactly the already verified affine inverse covers on
the arc and completion. These are literal identities of opens of
the same schemes along the already checked cartesian maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5ActualAffine
open KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5IndependentOldImageOpen (W : (literalSixChartScheme K).Opens) :
    (independentOldRawScheme K).Opens :=
  (nativeToIndependentOldRawIso K).inv ⁻¹ᵁ W

theorem nativeD5IndependentOldImageOpen_reads (W : (literalSixChartScheme K).Opens) :
    (nativeToIndependentOldRawIso K).hom ⁻¹ᵁ nativeD5IndependentOldImageOpen K W = W :=
  nativeActualIso_doublePreimage (nativeToIndependentOldRawIso K).symm W

theorem nativeD5IndependentOldFiniteFace_reads_arc (c : K) (s : Finset (Fin 6)) :
    (originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom) ⁻¹ᵁ
      nativeD5IndependentOldImageOpen K (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) =
      nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s := by
  change originalSixArcToOld K c ⁻¹ᵁ ((nativeToIndependentOldRawIso K).hom ⁻¹ᵁ
    nativeD5IndependentOldImageOpen K (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)) = _
  rw [nativeD5IndependentOldImageOpen_reads K, nativeD5ArcFiniteFace_actualInverse K c s]

theorem nativeD5IndependentOldFiniteFace_reads_completed (c i : K) (hi : i ^ 2 = -1)
    (s : Finset (Fin 6)) :
    (originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom) ⁻¹ᵁ
      nativeD5IndependentOldImageOpen K (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) =
      nativeAtlasFiniteIntersection (nativeD5CompletedSixOrderedAtlas K c i hi) s := by
  change originalSixCompletedToArc K c i hi ⁻¹ᵁ
    ((originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom) ⁻¹ᵁ
      nativeD5IndependentOldImageOpen K (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)) = _
  rw [nativeD5IndependentOldFiniteFace_reads_arc K c s, nativeD5CompletedFiniteFace_actualInverse K c i hi s]

#print axioms nativeD5IndependentOldImageOpen_reads
#print axioms nativeD5IndependentOldFiniteFace_reads_arc
#print axioms nativeD5IndependentOldFiniteFace_reads_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
