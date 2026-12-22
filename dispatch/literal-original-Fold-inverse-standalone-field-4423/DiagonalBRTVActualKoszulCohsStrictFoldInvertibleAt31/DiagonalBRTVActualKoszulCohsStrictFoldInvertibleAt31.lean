import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralQuasiInvertible31

/-! Type the strictly source/target-specific boundary certificate
before the generic inversion-data constructor consumes it. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
open DiagonalClasses (onCycles)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsStrictFold_invertibleAt31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
      (Table.degreeZero (onCycles ((actualCohsFoldLiteralReadback31 F).chain A B) 0
        (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f)))) := by
  let g : A.val ⟶ B.val := f
  have hq : quasi31 F g := hf
  have h := actualCohsFoldLiteral_quasiInvertible31 (A:=A) (B:=B) g hq
  change (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
    (Table.degreeZero (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) g))
  exact h

#print axioms actualKoszulCohsStrictFold_invertibleAt31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
