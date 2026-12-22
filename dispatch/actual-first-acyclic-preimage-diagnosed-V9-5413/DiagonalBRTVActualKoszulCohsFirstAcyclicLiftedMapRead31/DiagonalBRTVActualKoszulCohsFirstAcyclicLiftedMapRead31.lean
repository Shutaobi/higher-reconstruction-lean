import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! Isolate only the component of the fixed two ordinary functors on a
strict arrow, with the exact original and lifted H⁰ carriers typed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31 liftTableHZeroUp31)
universe u
variable {k I : Type u} [Field k]

variable {F : P k I} {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsFirstAcyclicLiftedMap_read31 (g : A ⟶ B) :
    (show (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).Hom A B 0 from
      (liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F)).map
        ((actualKoszulCohsStrictToHZero31 F).map g)) =
      liftHZeroEquiv31 (actualKoszulFiniteProjectiveCohsTable31 F) A B
        (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) g)) :=
  rfl

#print axioms actualKoszulCohsFirstAcyclicLiftedMap_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
