import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedNative31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKStrict31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDescentNatIso31

/-! The checked first native Fold, pulled back to the actual projective Cohs H⁰ projection, agrees with the original literal Fold on every H⁰ class. The exact strict-arrow naturality lifts via actual strictly represented H⁰ classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsFirstFoldThroughNativeHZero31 (a : Affine F) :
    actualKoszulCohsHZeroToNative31 F ⋙ actualKoszulCohsDerivedFoldOnK31 a ≅ actualCohsFoldLiteralHZeroFunctor31 F := by
  let p := actualKoszulCohsStrictToHZero31 F
  let N := actualKoszulCohsHZeroToNative31 F
  let G := actualKoszulCohsDerivedFoldOnK31 a
  let H := actualCohsFoldLiteralHZeroFunctor31 F
  let c : p ⋙ (N ⋙ G) ≅ p ⋙ H :=
    (Functor.associator p N G).symm ≪≫
      Functor.isoWhiskerRight (actualKoszulCohsHZeroToNativeStrictFac31 F) G ≪≫
      actualKoszulCohsDerivedFoldOnK_strict31 a
  exact actualKoszulCohsHZero_descentNatIso31 (N ⋙ G) H c

#print axioms actualKoszulCohsFirstFoldThroughNativeHZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
