import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawDecodeBlock31

/-! Actual left inverse of raw word evaluation, for every source,
target and total degree. This does not assert that an arbitrary model
with the existence-only record is generated. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

theorem jetRawDecoder_word31 (A B : X) (q : ℤ) :
    (Q.jetRawDecoder31 A B q).comp (Q.literalRawWordEval31 A B q) = LinearMap.id := by
  apply jetRawWordLin_ext31
  intro n x
  change Q.jetRawDecoder31 A B q (Q.literalRawWordEval31 A B q (literalRawWordIn31 A B q n x)) =
    literalRawWordIn31 A B q n x
  rw [Q.literalRawWordEval_in31]
  exact LinearMap.congr_fun (Q.jetRawDecoder_block31 n A B q) x

theorem jetRawDecoder_leftInverse31 (A B : X) (q : ℤ) :
    Function.LeftInverse (Q.jetRawDecoder31 A B q) (Q.literalRawWordEval31 A B q) :=
  fun x => LinearMap.congr_fun (Q.jetRawDecoder_word31 A B q) x

theorem literalRawWordEval_injective31 (A B : X) (q : ℤ) :
    Function.Injective (Q.literalRawWordEval31 A B q) :=
  (Q.jetRawDecoder_leftInverse31 A B q).injective

#print axioms jetRawDecoder_word31
#print axioms jetRawDecoder_leftInverse31
#print axioms literalRawWordEval_injective31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
