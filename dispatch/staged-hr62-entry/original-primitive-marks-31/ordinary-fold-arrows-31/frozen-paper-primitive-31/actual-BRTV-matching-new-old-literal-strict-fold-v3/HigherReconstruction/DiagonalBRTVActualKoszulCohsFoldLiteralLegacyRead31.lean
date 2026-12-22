import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralHZero31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralArrows31

/-! The new all-degree strict Fold restricts to the pre-existing original
ordinary Fold model on the same bases and the same strict arrow.
This does not identify an arbitrary marked comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
open Z2.FiniteMF
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualCohsFoldLiteral_legacyEvenBasis31 (A : actualKoszulFiniteProjectiveObj31 F) :
    foldFramedBasis31 A.val A.property 0 = powerEvenBasis31 (foldTotalFiniteMF31 A.val A.property) := rfl

theorem actualCohsFoldLiteral_legacyOddBasis31 (A : actualKoszulFiniteProjectiveObj31 F) :
    foldFramedBasis31 A.val A.property 1 = powerOddBasis31 (foldTotalFiniteMF31 A.val A.property) := rfl

theorem actualCohsFoldLiteral_legacyLabel31 (A : actualKoszulFiniteProjectiveObj31 F) :
    actualCohsFoldLabel31 A = foldLiteralLabel31 A.val A.property := rfl

theorem actualCohsFoldLiteral_legacyRaw31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A.val ⟶ B.val) :
    HEq (Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralStrictCycle31 f).val)
      (Z2.raw (algebraMap k (P k I)) (foldLiteralClosed31 A.property B.property f).val) := by
  apply heq_of_eq
  rw [actualCohsFoldLiteralStrictCycle_raw31,foldFramedRaw_even31 A.property B.property _ (by decide)]
  have hf := framedPowerSeriesClosed_raw31 (Q:=foldTotalFiniteMF31 A.val A.property)
    (T:=foldTotalFiniteMF31 B.val B.property)
    (foldParityRangeMap31 f 0) (foldParityRangeMap31 f 1)
    (foldParityRangeMap_d31 f 0 1 (by decide)).symm
    (foldParityRangeMap_d31 f 1 0 (by decide)).symm
  change Z2.raw (algebraMap k (P k I)) (foldLiteralClosed31 A.property B.property f).val = _ at hf
  rw [hf]
  unfold foldFramedBlock31 framedEvenMatrix31
  rw [foldParityRangeHom_strictZero31 f 0,foldParityRangeHom_strictZero31 f 1]
  apply Matrix.ext
  intro i j
  rcases i with (i|i) <;> rcases j with (j|j)
  · simp only [Matrix.fromBlocks_apply₁₁,LinearMap.toMatrix_apply]
    rw [actualCohsFoldLiteral_legacyEvenBasis31 A,actualCohsFoldLiteral_legacyEvenBasis31 B]
    rfl
  · rfl
  · rfl
  · simp only [Matrix.fromBlocks_apply₂₂,LinearMap.toMatrix_apply]
    rw [actualCohsFoldLiteral_legacyOddBasis31 A,actualCohsFoldLiteral_legacyOddBasis31 B]
    rfl

#print axioms actualCohsFoldLiteral_legacyEvenBasis31
#print axioms actualCohsFoldLiteral_legacyOddBasis31
#print axioms actualCohsFoldLiteral_legacyLabel31
#print axioms actualCohsFoldLiteral_legacyRaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
