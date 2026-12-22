import HigherReconstruction.DiagonalBRTVActualCWWordLiftOriginalHZero31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordThetaPerfSame31

/-! The left CY/CW edge of the actual quartet has H⁰ equal up to
the specified tag and Hom-lift maps to the same canonical Θ.
The comparison holds on the original native second localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient FormalDiagonalHessian PointRecovery.Morita TableHomLift31
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R I : Type u} [CommRing R] [Algebra k R]
variable [IsLocalRing R] [Fintype I] {F : P k I} (s : Fibre k R F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R
local notation "CW" => actualCW73FirstDerivedHomInvariant31 k (R:=R)

def actualCWWordUnliftedThetaIso31 :
    wordImageAfterPerf31 (R:=R) k ⋙ actualSYWordHZeroFunctor31 k CW ≅
      (actualSYReferenceSecondEquiv31 k s hCW).functor := by
  let W := wordImageAfterPerf31 (R:=R) k
  let G := actualSYWordHZeroFunctor31 k CW
  let D := actualSYHZeroFromTable31 k (R:=R)
  let T := actualSYHZeroToTable31 k (R:=R)
  exact (Functor.rightUnitor (W ⋙ G)).symm ≪≫
    Functor.isoWhiskerLeft (W ⋙ G) (eqToIso (actualSYHZeroFromToTable31 k (R:=R)).symm) ≪≫
    (Functor.associator (W ⋙ G) D T).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator W G D) T ≪≫
    Functor.isoWhiskerRight (eqToIso (actualSYWordTheta_afterPerf_same31 k CW)) T

def actualCWQuartetLeftTheta31 :
    (wordImageAfterPerf31 (R:=R) k ⋙ nativeWordStandardHZeroFunctor31 k Kᵣ) ⋙
      (nativeWordCWQuasiEquiv31 k s hCW).originalHZeroEquiv31.functor ≅
    (actualSYReferenceSecondEquiv31 k s hCW).functor ⋙
      liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg := by
  let W := wordImageAfterPerf31 (R:=R) k
  let U := nativeWordStandardHZeroFunctor31 k Kᵣ
  let L := actualCWWordOriginalHZeroLifted31 k s hCW
  let G := actualSYWordHZeroFunctor31 k CW
  let Up := liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  exact Functor.associator W U L ≪≫ Functor.isoWhiskerLeft W (actualCWWordLiftOriginalHZeroIso31 k s hCW) ≪≫
    (Functor.associator W G Up).symm ≪≫ Functor.isoWhiskerRight (actualCWWordUnliftedThetaIso31 k s hCW) Up

#print axioms actualCWWordUnliftedThetaIso31
#print axioms actualCWQuartetLeftTheta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
