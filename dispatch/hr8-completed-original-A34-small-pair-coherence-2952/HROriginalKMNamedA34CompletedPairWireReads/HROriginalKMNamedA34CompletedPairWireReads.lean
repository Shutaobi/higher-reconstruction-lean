import HROriginalKMNamedA34CompletedChartPresentations
import HROriginalKMNamedA34AtlasPairPushouts

/-! Separate the two small literal old-wire reads before elaborating
a pushout about the completed pair. In particular the proof does not
ask the elaborator to reduce two giant categorical pushout predicates. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedPairPresentations

open GenericDoubleRoot Weyl Singular
open UniversalResidual OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
open OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts
open HROriginalKMSixArcPairPrincipal HROriginalKMNamedA34CompletedChartPresentations
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem namedA34ThirdPairSurface_read :
    (originalSixSurfacePair K (some (2 : Fin 5)) (some (3 : Fin 5)) :
      HROriginalWireBase.Surface K →+* SwitchedPivot K 2 (slotBand 2 3)) =
    (namedA34ThirdPairFromOldV (K := K)).comp (a34OldVSurfaceRead K) :=
  RingHom.ext fun _ => rfl

theorem namedA34FourthPairSurface_read :
    (originalSixSurfacePair K (some (3 : Fin 5)) (some (2 : Fin 5)) :
      HROriginalWireBase.Surface K →+* SwitchedPivot K 3 (slotBand 3 2)) =
    (namedA34FourthPairFromOldV (K := K)).comp (a34OldVSurfaceRead K) :=
  RingHom.ext fun _ => rfl

variable {K}
variable (c : K) (i : {z : K // z ^ 2 = -1})

def namedA34ThirdPairCompletedScalar : Local.BaseRing c →+* ThirdNextOpen c i :=
  (two34Coeff c i).comp (vChartScalar c i)

def namedA34FourthPairCompletedScalar : Local.BaseRing c →+* FourthPreviousOpen c i :=
  (three34Coeff c i).comp (vChartScalar c i)

#print axioms namedA34ThirdPairSurface_read
#print axioms namedA34FourthPairSurface_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedPairPresentations
