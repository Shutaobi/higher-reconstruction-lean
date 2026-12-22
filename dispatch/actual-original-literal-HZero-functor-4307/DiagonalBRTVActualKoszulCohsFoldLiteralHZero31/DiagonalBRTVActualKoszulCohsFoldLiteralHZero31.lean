import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralChain31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralUnit31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralMul31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsClosedZero31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedHZeroReadback31

/-! The actual Fold strict maps induce the true degree-zero functor to
the original literal table, independently of inverting quasi maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

open DiagonalClasses (onCycles)

def actualCohsFoldLiteralReadback31 (F : P k I) :
    Table.ClosedHZeroReadback31 (actualKoszulFiniteProjectiveCohsTable31 F)
      (Z2.literal (algebraMap k (P k I)) F).dg where
  obj := actualCohsFoldLabel31
  chain := actualCohsFoldLiteralChain31
  one := actualCohsFoldLiteral_one31
  mulZero {A B C} x y := actualCohsFoldLiteral_mul31 A B C (zero_add (0 : ℤ)) x.val y.val

def actualCohsFoldLiteralHZeroFunctor31 (F : P k I) :
    Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤
      Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg :=
  Table.closedHZeroReadbackFunctor31 (actualCohsFoldLiteralReadback31 F)

def actualCohsFoldSourceStrictCycle31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A.val ⟶ B.val) :
    (actualKoszulFiniteProjectiveCohsTable31 F).ZMap A B 0 :=
  ⟨(actualKoszulCohsClosedZeroEquiv31 A.val B.val f).val,
    Subtype.ext (actualKoszulCohsClosedZeroEquiv31 A.val B.val f).property⟩

def actualCohsFoldLiteralStrictCycle31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A.val ⟶ B.val) :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B) 0 :=
  onCycles (actualCohsFoldLiteralChain31 A B) 0 (actualCohsFoldSourceStrictCycle31 f)

theorem actualCohsFoldLiteralStrictCycle_raw31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A.val ⟶ B.val) :
    Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralStrictCycle31 f).val =
      foldFramedRaw31 A.property B.property (ofChain (A:=A.val.base) (B:=B.val.base) f.val).val := rfl

#print axioms actualCohsFoldLiteralReadback31
#print axioms actualCohsFoldLiteralHZeroFunctor31
#print axioms actualCohsFoldLiteralStrictCycle_raw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
