import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawGeneratedRange31
import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreGenerated31

/-! The actual constructed word core has raw carriers surjectively
covered by the literal direct-sum-of-tensors, for every grade and
with the original epsilon and composition. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

theorem wordCoreLiteralRawEval_covers31 :
    Q.wordCoreModel31.ActualLiteralRawEvalCovers31 :=
  Q.wordCoreModel31.literalRawWord_onto_of_actualSpanned31 Q.wordCoreModel_spanned31

#print axioms wordCoreLiteralRawEval_covers31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
