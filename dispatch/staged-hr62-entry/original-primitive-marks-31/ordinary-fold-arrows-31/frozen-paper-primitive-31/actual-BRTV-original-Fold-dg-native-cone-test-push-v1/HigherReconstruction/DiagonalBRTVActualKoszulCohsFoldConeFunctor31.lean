import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralDgReadback31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! The verified Fold on the source's entire actual Hom complexes is exactly the existing strict cone-push functor, without imposing quasi-fully-faithfulness before localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]

def actualKoszulCohsFoldConeFunctor31 (F : P k I) :
    Table.StrictConeFunctor31 (actualKoszulFiniteProjectiveCohsTable31 F)
      (Z2.literal (algebraMap k (P k I)) F).dg (actualCohsFoldLabel31 (F:=F)) where
  map A B := (actualCohsFoldLiteralDgReadback31 F).chain A B
  unit A := (actualCohsFoldLiteralDgReadback31 F).one A
  comp {A B C p q n} e x y := (actualCohsFoldLiteralDgReadback31 F).mul (A:=A) (B:=B) (C:=C)
    (p:=p) (q:=q) (n:=n) e x y

#print axioms actualKoszulCohsFoldConeFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
