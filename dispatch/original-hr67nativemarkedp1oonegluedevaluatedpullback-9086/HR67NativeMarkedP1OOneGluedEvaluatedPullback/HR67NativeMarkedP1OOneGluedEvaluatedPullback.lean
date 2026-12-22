import HigherReconstruction.HR67NativeMarkedP1OOneGlued
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-! Evaluation over a genuine open preserves the same global
degree-one gluing pullback. Its projections are the two actual
chosen frame maps, not new coordinates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

abbrev nativeSameFMarkedP1OOneEvaluation (W : (markedP1 R).Opens) :=
  SheafOfModules.evaluation.{u} (markedP1 R).ringCatSheaf (op W)

theorem nativeSameFMarkedP1OOneGluedEvaluated_isPullback (W : (markedP1 R).Opens) :
    IsPullback
      ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneLeftFrame R))
      ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneRightFrame R))
      ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneLeftOverlap R))
      ((nativeSameFMarkedP1OOneEvaluation R W).map (nativeSameFMarkedP1OOneRightOverlap R)) :=
  IsPullback.of_isLimit
    (isLimitOfHasPullbackOfPreservesLimit (nativeSameFMarkedP1OOneEvaluation R W)
      (nativeSameFMarkedP1OOneLeftOverlap R) (nativeSameFMarkedP1OOneRightOverlap R))

#print axioms nativeSameFMarkedP1OOneGluedEvaluated_isPullback
end HigherReconstruction.D5ActualAffine
end
