import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedRawComp31

/-! Strict composition of original native Cohs and literal framed Fold,
preserving the exact source degree transport and old target entries. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualCohsFoldLiteral_mul31 (A B C : actualKoszulFiniteProjectiveObj31 F)
    {p q n : ℤ} (e : p+q=n)
    (x : ((actualKoszulFiniteProjectiveCohsTable31 F).hom B C).X p)
    (y : ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B).X q) :
    actualCohsFoldLiteralLinear31 A C n ((actualKoszulFiniteProjectiveCohsTable31 F).m e x y) =
      (Z2.literal (algebraMap k (P k I)) F).dg.m e
        (actualCohsFoldLiteralLinear31 B C p x) (actualCohsFoldLiteralLinear31 A B q y) := by
  apply Subtype.ext
  change foldFramedRaw31 A.property C.property (actualCohsTableComp31 e x y).val =
    Z2.raw (algebraMap k (P k I)) _
  rw [actualCohsTableComp_read31, foldFramedRaw_regrade31]
  have hh := Z2.entry_mul (f:=F) (q:=actualCohsFoldLabel31 A)
    (r':=actualCohsFoldLabel31 B) (t:=actualCohsFoldLabel31 C)
    (algebraMap k (P k I)) e (actualCohsFoldLiteralLinear31 B C p x)
      (actualCohsFoldLiteralLinear31 A B q y)
  rw [actualCohsFoldLiteralLinear_read31 B C p x, actualCohsFoldLiteralLinear_read31 A B q y] at hh
  exact (foldFramedRaw_comp31 A.property B.property C.property y.val x.val).trans hh.symm

#print axioms actualCohsFoldLiteral_mul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
