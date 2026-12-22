import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31
import HigherReconstruction.DiagonalBRTVTableHomLiftPreForward31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31
import HigherReconstruction.DiagonalBRTVMarkedConeClass31

/-! The cone used for the named first denominator family is the
actual represented cone of the identical class in the sized source,
with the raw native cone test lifted componentwise. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftHZeroEquiv31 liftHZeroEquiv31_cls upTest31 upTest_represents31)
open DiagonalClasses (cls)
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsFirstDrinfeldLiftConeOverStrictClass31 (f : A ⟶ B) :
    (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).ConeOverClass31
      (liftHZeroEquiv31 (actualKoszulFiniteProjectiveCohsTable31 F) A B
        (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)))
      (actualKoszulCohsProjectiveCone31 f) := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let c := actualKoszulCohsProjectiveConeTest31 f
  let x := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f
  refine ⟨upTest31 c,?_,upTest_represents31 (actualKoszulCohsProjectiveConeRepresents31 f)⟩
  change cls ((liftTable L).hom A B) 0 (upTest31 c).f = liftHZeroEquiv31 L A B (cls (L.hom A B) 0 x)
  rw [liftHZeroEquiv31_cls]
  apply congrArg (cls ((liftTable L).hom A B) 0)
  apply Subtype.ext
  exact congrArg (fun z : L.ZMap A B 0 => ULift.up z.val) (actualKoszulCohsProjectiveConeTest_f31 f)

#print axioms actualKoszulCohsFirstDrinfeldLiftConeOverStrictClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
