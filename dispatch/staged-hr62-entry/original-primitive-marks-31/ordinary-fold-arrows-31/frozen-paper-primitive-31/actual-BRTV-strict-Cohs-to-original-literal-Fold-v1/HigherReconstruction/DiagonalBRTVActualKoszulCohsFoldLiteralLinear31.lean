import HigherReconstruction.DiagonalBRTVActualKoszulCohsTable31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedLinear31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Source and target of the genuine unlocalized Fold map.
The target is the original Z2.literal model on the same formal P,F. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualCohsFoldLabel31 (A : actualKoszulFiniteProjectiveObj31 F) : Z2.Label F :=
  ULift.up (foldFramedFactor31 A.val A.property)

def actualCohsFoldLiteralLinear31 (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) :
    ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B).X n →ₗ[k]
      ((Z2.literal (algebraMap k (P k I)) F).dg.hom
        (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B)).X n where
  toFun x := foldFramedEntry31 A.property B.property x.val
  map_add' x y := by
    apply Subtype.ext
    exact foldFramedRaw_add31 A.property B.property x.val y.val
  map_smul' a x := by
    apply Subtype.ext
    exact foldFramedRaw_smul31 A.property B.property (algebraMap k (P k I) a) x.val

theorem actualCohsFoldLiteralLinear_read31 (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ)
    (x : ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B).X n) :
    Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralLinear31 A B n x) =
      foldFramedRaw31 A.property B.property x.val := rfl

#print axioms actualCohsFoldLabel31
#print axioms actualCohsFoldLiteralLinear31
#print axioms actualCohsFoldLiteralLinear_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
